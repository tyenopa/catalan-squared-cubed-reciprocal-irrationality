import Lean.Elab.Command
import Lean.Util.CollectAxioms
import CatalanIrrationalityLean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let projectModules := env.header.moduleNames.filter fun n =>
    n.toString == "CatalanIrrationalityLean" ||
    n.toString.startsWith "CatalanIrrationalityLean."
  let projectIndices := projectModules.filterMap env.getModuleIdx?
  let localEntries := env.constants.toList.filter fun (n, _) =>
    (env.getModuleIdxFor? n).any projectIndices.contains
  let names := localEntries.filterMap fun (n, info) =>
    if !info.isUnsafe && !info.isPartial then some n else none
  for (n, info) in localEntries do
    if info.isUnsafe || info.isPartial then
      liftIO <| IO.println s!"EXCLUDED\t{n}\tunsafe={info.isUnsafe} partial={info.isPartial}"
  for n in [`catalan, `Irrational, `Real.log] do
    let some idx := env.getModuleIdxFor? n | throwError "No origin for {n}"
    let some mod := env.header.moduleNames[idx.toNat]? | throwError "No module for {n}"
    unless mod.toString.startsWith "Mathlib." do
      throwError "Unexpected origin {mod} for {n}"
    liftIO <| IO.println s!"ORIGIN\t{n}\t{mod}"
  let ok := [`propext, `Classical.choice, `Quot.sound]
  for n in names.toArray.qsort (fun x y => x.toString < y.toString) do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless ok.contains ax do
        throwError "{n} has unapproved axiom {ax}"
    liftIO <| IO.println s!"DECL\t{n}\t{axs.toList.map Name.toString}"
  liftIO <| IO.println s!"TOTAL\t{names.length}\tPRIVATE\t{(names.filter isPrivateName).length}\tMODULES\t{projectModules}"
