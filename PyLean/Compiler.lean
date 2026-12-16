import PyLean.Core

/- Control flow over arbitrary effect states. The interpreter walks syntax and
   returns intermediate states. The compiler fuses sequences into continuations,
   implements iteration with a library fold and has no runtime syntax dispatch. -/
namespace PyLean.Machine

inductive Cmd (σ : Type) where
  | step (op : σ → σ)
  | seq (a b : Cmd σ)
  | branch (p : σ → Bool) (yes no : Cmd σ)
  | rep (n : Nat) (a : Cmd σ)

variable {σ : Type}

def iterate (f : σ → σ) : Nat → σ → σ
  | 0, s => s
  | n+1, s => iterate f n (f s)

def eval : Cmd σ → σ → σ
  | .step f, s => f s
  | .seq a b, s => eval b (eval a s)
  | .branch p a b, s => if p s then eval a s else eval b s
  | .rep n a, s => iterate (eval a) n s

def compile : Cmd σ → (σ → σ) → σ → σ
  | .step f, k => k ∘ f
  | .seq a b, k => compile a (compile b k)
  | .branch p a b, k =>
    let y := compile a k
    let n := compile b k
    fun s => if p s then y s else n s
  | .rep n a, k =>
    let body := compile a id
    fun s => k ((List.range n).foldl (fun t _ => body t) s)

theorem fold_iterate (f : σ → σ) (xs : List Nat) (s : σ) :
    xs.foldl (fun t _ => f t) s = iterate f xs.length s := by
  induction xs generalizing s <;> simp [iterate, *]

theorem correctness (c : Cmd σ) (k : σ → σ) (s : σ) :
    compile c k s = k (eval c s) := by
  induction c generalizing k s with
  | step => rfl
  | seq _ _ ha hb => simp only [compile,eval,ha,hb]
  | branch p a b ha hb => simp only [compile,eval,ha,hb]; split <;> rfl
  | rep n a ha =>
    have h : compile a id = eval a := funext (ha id)
    simp [compile, h, fold_iterate, eval]

/-- A local invariant is also an invariant of the compiled iteration. -/
theorem invariant (body : Cmd σ) (I : σ → Prop)
    (step : ∀ s, I s → I (eval body s)) (s : σ) (h : I s) (n : Nat) :
    I (compile (.rep n body) id s) := by
  rw [correctness, id, eval]
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (step s h)

/-- A module body may depend on a recursively linked environment. -/
structure Module (ι ο : Type) where
  init : ι → σ
  code : (ι → ο) → Cmd σ
  observe : σ → ο
  timeout : ο

variable {ι ο : Type}
def execute (m : Module (σ := σ) ι ο) (run : Cmd σ → σ → σ) : Nat → ι → ο
  | 0, _ => m.timeout
  | n+1, x => m.observe (run (m.code (execute m run n)) (m.init x))

def source (m : Module (σ := σ) ι ο) := execute m eval
def target (m : Module (σ := σ) ι ο) := execute m (fun c => compile c id)

theorem link (m : Module (σ := σ) ι ο) (n : Nat) : source m n = target m n := by
  unfold source target
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [execute, ih, correctness, id]

def certificate (m : Module (σ := σ) ι ο) (n : Nat) : Certificate ι ο :=
  ⟨source m n, target m n, congrFun (link m n)⟩

/-- Linking a separately verified dependency preserves a caller's observations. -/
theorem substitute {α β : Type} (c : Certificate α β)
    (caller : (α → β) → Module (σ := σ) ι ο) (n : Nat) :
    source (caller c.source) n = target (caller c.target) n := by
  rw [show c.source = c.target from funext c.preserves, link]

end PyLean.Machine
