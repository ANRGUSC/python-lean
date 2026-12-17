import PyLean.Escape

namespace PyLean.Replace.Markup
open Generated

/-- Independent specification. Each input character produces one output token. -/
def token (c : Char) : List Char :=
  if c = '<' then "&lt;".toList else
  if c = '>' then "&gt;".toList else
  if c = '&' then "&amp;".toList else
  if c = '"' then "&#34;".toList else
  if c = '\'' then "&#39;".toList else [c]

theorem matches_token (c : Char) : lookup fused c = token c := by
  change lookup [('&',"&amp;".toList), ('>',"&gt;".toList), ('<',"&lt;".toList),
    ('\'',"&#39;".toList), ('"',"&#34;".toList)] c = token c
  by_cases h₁ : c = '<'
  · subst c; decide
  by_cases h₂ : c = '>'
  · subst c; decide
  by_cases h₃ : c = '&'
  · subst c; decide
  by_cases h₄ : c = '"'
  · subst c; decide
  by_cases h₅ : c = '\''
  · subst c; decide
  simp [lookup,token,h₁,h₂,h₃,h₄,h₅]

theorem correctness (xs : List Char) :
    denotes "_escape_inner" original rules xs (xs.flatMap token) ∧
    run fused xs = xs.flatMap token := by
  have h : run fused xs = xs.flatMap token := by rw [run, funext matches_token]
  exact ⟨h ▸ exact_source xs, h⟩

theorem bounded (xs : List Char) :
    xs.length ≤ (run fused xs).length ∧ (run fused xs).length ≤ 5 * xs.length := by
  rw [(correctness xs).2]
  induction xs with
  | nil => simp
  | cons c cs ih =>
    have t : 1 ≤ (token c).length ∧ (token c).length ≤ 5 := by
      unfold token
      repeat' first | split | decide | simp
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega
end PyLean.Replace.Markup
