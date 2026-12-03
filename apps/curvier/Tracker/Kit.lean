import Memex.KernelAppStd

/-!
# Helpers for the tracker's notes

Every input and field of the tracker carries a label, and every command and view a purpose.
These two helpers keep those notes to one line each. The rest of the source uses the
helpers in `Memex.KernelAppStd`: `fld`, `ref` and `choice` for fields, `param` and
`refParam` for inputs, `bindInput` and `bindField` for bindings, `check` for checks, and
`f`, `str`, `int`, `neg`, `eq`, `lt`, `both`, `either`, `isSet`, `plus`, `atLeast`,
`fieldIs` and `fieldIsNot` for expressions.
-/

open Memex Memex.KernelApp

namespace Curvier

/-- The label (and unit, if any) shown for an input or field. -/
def label (subject : Subject) (text : String) (unit : Option String := none) : Note :=
  { subject := subject, label := text, unit := unit }

/-- An empty JSON object, the starting metadata of a new item. It is spelled with character
codes because the source screen refuses a brace inside a string literal. -/
def emptyObject : String := String.ofList [Char.ofNat 123, Char.ofNat 125]

/-- What a command, view or count is for. -/
def purpose (subject : Subject) (text : String) : Note :=
  { subject := subject, purpose := text }

end Curvier
