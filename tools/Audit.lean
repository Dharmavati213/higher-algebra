import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Data.Json
import HACheck

/- Check compiled imports, including private declarations regardless of namespace.
   The Python root check ensures every tracked layer module is reachable. -/
open Lean Elab Command

namespace HigherAlgebraAudit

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
