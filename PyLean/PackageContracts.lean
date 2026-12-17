import PyLean.PackageFunctions
namespace PyLean.Frontier
open PyLean.Py PyLean.Machine

theorem format_text (a v : String) (flag : Bool) :
    result (target b1xaf0b7a074754bbe 128 [.str a,.str v,.b flag]) =
      .ok (.str ("_setattr('" ++ a ++ "', " ++ v ++ ")")) := by rfl

theorem flag_independent (a v : String) (x y : Bool) :
    result (source b1xaf0b7a074754bbe 128 [.str a,.str v,.b x]) =
    result (target b1xaf0b7a074754bbe 128 [.str a,.str v,.b y]) := by
  rw [link, format_text, format_text]

theorem header_empty (flag : Bool) :
    result (target b3xea23deb5643803b 128 [.str "",.b flag]) = .ok (.str "") := by rfl

end PyLean.Frontier
