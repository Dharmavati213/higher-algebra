import Lean.Elab.Command
import Lean.Elab.Deriving.FromToJson
import Lean.Data.Json
import HACheck

/- Compare the declarations in the compiled environment, including the module that
   introduced each name. Run after checking generated roots and axiom dependencies. -/
open Lean Elab Command

namespace HigherAlgebraCorrespondence

private structure Row where
  ref : String
  spec_module : String
  book_module : String
  spec : String
  proof : String
  implementation : String
  mode : String
  deriving FromJson

private def lookup (env : Environment) (s : String) : CommandElabM (ConstantInfo × Name) := do
  let n := s.toName
  let some ci := env.find? n | throwError "unknown declaration {s}"
  let some idx := env.getModuleIdxFor? n | throwError "missing module for {s}"
  return (ci, env.header.moduleNames[idx.toNat]!)

/-- Compare arbitrary universes by position. Never test only level zero. -/
private def checkTarget (env : Environment) (spec decl : ConstantInfo)
    (named : Bool) : CommandElabM Unit := do
  unless spec.levelParams.length == decl.levelParams.length do
    throwError "universe arity mismatch: {spec.name} and {decl.name}"
  let levels := spec.levelParams.map Level.param
  let target := mkConst spec.name levels
  let actual := decl.instantiateTypeLevelParams levels
  if named then
    unless actual.consumeMData == target do
      throwError "{decl.name} must state the named target {spec.name}"
  else
    match Kernel.isDefEq env {} target actual with
    | .ok true => pure ()
    | .ok false => throwError "type mismatch: {decl.name} does not have target {spec.name}"
    | .error _ => throwError "kernel comparison failed: {decl.name} and {spec.name}"

private def check (env : Environment) (row : Row) : CommandElabM Unit := do
  let (spec, sm) ← lookup env row.spec
  unless (`HASpec).isPrefixOf sm && sm == row.spec_module.toName do
    throwError "{spec.name} belongs to {sm}, expected {row.spec_module}"
  let .defnInfo _ := spec | throwError "{spec.name} must be a definition"
  unless spec.type == mkSort .zero do
    throwError "{spec.name} must have type Prop"
  if row.mode == "spec" then
    unless row.book_module.isEmpty && row.proof.isEmpty && row.implementation.isEmpty do
      throwError "a specification-only row cannot claim a proof"
    return
  let (proof, bm) ← lookup env row.proof
  let (impl, im) ← lookup env row.implementation
  unless (`HABook).isPrefixOf bm && bm == row.book_module.toName do
    throwError "{proof.name} belongs to {bm}, expected {row.book_module}"
  if HigherAlgebraAudit.interfaceModule im ||
      [`HASpec, `HABook, `HACheck].any (·.isPrefixOf im) then
    throwError "{impl.name} belongs to a forbidden implementation module {im}"
  let .thmInfo thm := proof | throwError "{proof.name} must be a theorem"
  let .thmInfo _ := impl | throwError "{impl.name} must be a theorem"
  checkTarget env spec proof true
  match row.mode with
  | "exact" => checkTarget env spec impl false
  | "derived" => pure ()
  | other => throwError "unknown correspondence mode {other}"
  unless thm.value.getUsedConstants.contains impl.name do
    throwError "{proof.name} does not directly reference {impl.name} in its proof"

run_cmd do
  let text ← IO.FS.readFile ".lake/ha-correspondence.json"
  let decoded : Except String (Array Row) := Json.parse text >>= fromJson?
  let .ok rows := decoded | throwError "invalid .lake/ha-correspondence.json"
  let env ← getEnv
  let mut seen : NameSet := {}
  for row in rows do
    for s in [row.spec, row.proof] do
      unless s.isEmpty do
        let n := s.toName
        if n.isInternal || isPrivateName n then throwError "HA {row.ref}: non-public name {n}"
        if seen.contains n then throwError "HA {row.ref}: duplicate name {n}"
        seen := seen.insert n
    try check env row
    catch ex => throwError "HA {row.ref}: {ex.toMessageData}"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let source := (`HASpec).isPrefixOf mod
    unless source || (`HABook).isPrefixOf mod do continue
    for ci in data.constants do
      let n := ci.name
      if n.isInternal || isPrivateName n || seen.contains n then continue
      match ci with
      | .defnInfo d =>
        if source && d.type == mkSort .zero then
          throwError "unregistered specification {n} in {mod}"
      | .thmInfo _ =>
        unless source do throwError "unregistered book theorem {n} in {mod}"
      | _ => pure ()
  logInfo m!"Checked {rows.size} correspondence records."

end HigherAlgebraCorrespondence
