module

public import Lentil.ProofMode.Basic

public meta section

namespace Lentil.ProofMode

open Lean Meta Elab Tactic

/--
`texit` is the inverse of `tstart`: it leaves the proof mode by
converting an `Entails`-shaped goal back into a raw `|-tl-` sequent whose
left-hand side is the conjunction of the proof-mode hypotheses.

For example, in a proof-mode context with `hp : p`, `hq : q`, and goal `r`,
```lean
texit
```
changes the proof state back to `(p ∧ q) |-tl- r`. A single hypothesis
`hp : p` becomes `p |-tl- r`. An empty proof-mode context becomes the
canonical `|-tl- r` (i.e. `valid r`), rather than the equivalent
`(⊤) |-tl- r`.

`texit at h` does the same to an ordinary Lean hypothesis `h` in `Entails` form,
such as one produced by `tstart ... at h`.
-/
syntax (name := tlExitTac) "texit" (Lean.Parser.Tactic.location)? : tactic

private def exitAtLocal (fvarId : FVarId) : TacticM Unit := withMainContext do
  let mainGoal ← getMainGoal
  let ty ← cleanupAnnotAndMore (← fvarId.getType)
  let (σ, _, _, hyps, rhs) ←
    parseCanonicalEntails ty m!"texit: {mkFVar fvarId} is not an Entails sequent, but {ty}"
  let preds := hyps.map (·.2)
  if preds.isEmpty then
    let thm ← mkAppM ``valid_eq_true_implies #[rhs]
    let proof ← mkAppM ``Eq.mpr #[thm, mkFVar fvarId]
    let newTy ← mkAppM ``Lentil.valid #[rhs]
    let res ← mainGoal.replace fvarId proof newTy
    replaceMainGoal [res.mvarId]
  else
    let lhs ← mkRepeatedAndExpr σ preds
    let newTy ← mkAppM ``Lentil.pred_implies #[lhs, rhs]
    replaceMainGoal [← mainGoal.replaceLocalDeclDefEq fvarId newTy]

private def exitAtTarget : TacticM Unit := withMainContext do
  let mainGoal ← getMainGoal
  let ty ← cleanupAnnotAndMore (← mainGoal.getType)
  let (σ, _, _, hyps, rhs) ←
    parseCanonicalEntails ty m!"texit: goal is not an Entails sequent, but {ty}"
  let preds := hyps.map (·.2)
  if preds.isEmpty then
    let thm ← mkAppM ``valid_eq_true_implies #[rhs]
    let thm ← mkAppM ``Eq.mp #[thm]
    let gs ← mainGoal.apply thm
    replaceMainGoal gs
  else
    let lhs ← mkRepeatedAndExpr σ preds
    let newGoal ← mkAppM ``Lentil.pred_implies #[lhs, rhs]
    let g' ← mainGoal.change newGoal
    replaceMainGoal [g']

elab_rules : tactic
  | `(tactic| texit $[$loc]?) =>
    withLocation (expandOptLocation (mkOptionalNode loc))
      (atLocal := exitAtLocal)
      (atTarget := exitAtTarget)
      (failed := fun _ => throwError "texit: no Entails sequent to exit at the given locations")

end Lentil.ProofMode
