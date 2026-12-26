import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Data.Json
import HACheck

/- Check compiled imports, including private declarations regardless of namespace.
   The Python root check ensures every tracked layer module is reachable. -/
open Lean Elab Command

namespace HigherAlgebraAudit

def roots : List Name := [`HigherAlgebra, `HASpec, `HABook, `HACheck]

def localModule (n : Name) : Bool := roots.any (·.isPrefixOf n)

def allowed (src dst : Name) : Bool := Id.run do
  if roots.contains src then return true
  if roots.contains dst || [`HigherToposTheory, `LeanFormalizations, `Mathlib].contains dst then
    return false
  if !localModule dst then return true
  if (`HigherAlgebra.Defs).isPrefixOf src then
    return (`HigherAlgebra.Defs).isPrefixOf dst
  if (`HigherAlgebra).isPrefixOf src then return (`HigherAlgebra).isPrefixOf dst
  if (`HASpec).isPrefixOf src then
    return (`HASpec).isPrefixOf dst || (`HigherAlgebra.Defs).isPrefixOf dst
  if (`HABook).isPrefixOf src then return !(`HACheck).isPrefixOf dst
  return true

#guard allowed `HASpec.Item `HigherAlgebra.Defs.Basic
#guard !allowed `HASpec.Item `HigherAlgebra.Stable.Basic
#guard !allowed `HigherAlgebra.Defs.Basic `HigherAlgebra.Stable.Basic
#guard !allowed `HigherAlgebra.Stable.Basic `HASpec.Item
#guard !allowed `HABook.Item `HACheck.Test
#guard !allowed `HABook.Item `HigherToposTheory
#guard allowed `HABook.Item `HASpec.Item

run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  let mut graph : Array (String × Array String) := #[]
  for mod in header.moduleNames, data in header.moduleData do
    unless localModule mod do continue
    let mut localDeps : Array String := #[]
    for dep in data.imports do
      unless allowed mod dep.module do
        throwError "forbidden import: {mod} → {dep.module}"
      if localModule dep.module then localDeps := localDeps.push dep.module.toString
    graph := graph.push (mod.toString, localDeps)
    for decl in data.constNames do
      count := count + 1
      for ax in ← Lean.collectAxioms decl do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{mod}: {decl} depends on forbidden axiom {ax}"
  if count == 0 then throwError "no declarations found, check the generated roots"
  IO.FS.writeFile ".lake/ha-imports.json" (toJson graph).compress
  logInfo m!"Checked layer imports and axiom dependencies for {count} declarations."

end HigherAlgebraAudit
