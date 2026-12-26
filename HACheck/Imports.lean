import Lean.Data.Name

/- Policy is about the declaring module, independently of declaration namespaces. -/
open Lean

namespace HigherAlgebraAudit

def roots : List Name := [`HigherAlgebra, `HASpec, `HABook, `HACheck]

def localModule (n : Name) : Bool := roots.any (·.isPrefixOf n)

/-- A small interface under its mathematical subject. Path syntax is checked by roots.py. -/
def interfaceModule : Name → Bool
  | .str parent "Defs" => parent != `HigherAlgebra && (`HigherAlgebra).isPrefixOf parent
  | _ => false

def allowed (src dst : Name) : Bool := Id.run do
  if roots.contains src then return true
  if roots.contains dst || [`HigherToposTheory, `LeanFormalizations, `Mathlib].contains dst then
    return false
  if !localModule dst then return true
  if interfaceModule src then return interfaceModule dst
  if (`HigherAlgebra).isPrefixOf src then return (`HigherAlgebra).isPrefixOf dst
  if (`HASpec).isPrefixOf src then return (`HASpec).isPrefixOf dst || interfaceModule dst
  if (`HABook).isPrefixOf src then return !(`HACheck).isPrefixOf dst
  return true

#guard allowed `HASpec.Item `HigherAlgebra.Stable.Exact.Defs
#guard allowed `HigherAlgebra.Stable.Defs `HigherAlgebra.Pointed.Defs
#guard allowed `HigherAlgebra.Stable.Exact `HigherAlgebra.Pointed.Suspension
#guard !allowed `HASpec.Item `HigherAlgebra.Defs
#guard !allowed `HASpec.Item `HigherAlgebra.Defs.Basic
#guard !allowed `HASpec.Item `HigherAlgebra.Stable.Basic
#guard !allowed `HigherAlgebra.Stable.Defs `HigherAlgebra.Pointed.Basic
#guard !allowed `HigherAlgebra.Stable.Basic `HASpec.Item
#guard !allowed `HABook.Item `HACheck.Test
#guard !allowed `HABook.Item `HigherToposTheory
#guard allowed `HABook.Item `HASpec.Item

end HigherAlgebraAudit
