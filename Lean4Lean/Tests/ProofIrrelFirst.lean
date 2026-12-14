import Lean4Lean.Environment

/-!
Regression test for the place of the proof irrelevance check in `isDefEqCore'`
(leanprover/lean4#15103): two proofs of the same proposition are found equal before either of
them is reduced.

    t n := Nat.rec (motive := fun _ => True) True.intro (fun _ ih => ih) n
    theorem thm : t 1000 = True.intro := Eq.refl (t 1000)

Reducing `t 1000` to weak head normal form takes an ι-step and two β-steps for each unit of the
numeral, each of them a nested call. With the check after `whnfCore`, as it was, comparing
`t 1000` with `True.intro` runs through all of them and exceeds the recursion depth given here;
with the check first, the two types are compared and the proof is left alone.

The declaration is built by hand, so that only the kernel path is exercised, and the outcome does
not depend on timing.
-/

namespace Lean4Lean.Tests.ProofIrrelFirst

open Lean

private def proof (n : Nat) : Expr :=
  let true := mkConst ``True
  mkApp4 (.const ``Nat.rec [.zero]) (.lam `_ (mkConst ``Nat) true .default) (mkConst ``True.intro)
    (.lam `n (mkConst ``Nat) (.lam `ih true (.bvar 0) .default) .default) (mkRawNatLit n)

private def thm (n : Nat) : Declaration :=
  let t := proof n
  .thmDecl {
    name := .num `L4LPI.thm n, levelParams := []
    type := mkApp3 (.const ``Eq [.zero]) (mkConst ``True) t (mkConst ``True.intro)
    value := mkApp2 (.const ``Eq.refl [.zero]) (mkConst ``True) t }

run_meta
  let env := (← getEnv).toKernelEnv
  let add (n : Nat) : MetaM (Option String) :=
    match Lean4Lean.addDecl env (thm n) (fuel := { recDepth := 200 }) with
    | .ok _ => pure none
    | .error e => return some (← (e.toMessageData {}).toString)
  -- control: the recursion depth is enough for everything except reducing the long proof
  if let some e ← add 3 then
    throwError "ProofIrrelFirst: the control with a three-step proof was rejected: {e}"
  if let some e ← add 1000 then
    throwError "ProofIrrelFirst: comparing a 1000-step proof of `True` with `True.intro` \
      at recursion depth 200 failed, so the proof was reduced: {e}"

end Lean4Lean.Tests.ProofIrrelFirst
