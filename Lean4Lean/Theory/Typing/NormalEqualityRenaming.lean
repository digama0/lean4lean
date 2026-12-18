import Lean4Lean.Theory.Typing.NormalEquality

namespace Lean4Lean.VEnv

open VExpr

/-- General context renaming preserves every normal-equality rule. -/
theorem NormalEq.weak'_of_ordered (hO : Ordered env) (W : Ctx.Lift' ρ Γ Γ')
    (H : NormalEq env U Γ e₁ e₂) :
    NormalEq env U Γ' (e₁.lift' ρ) (e₂.lift' ρ) := by
  induction H generalizing ρ Γ' with
  | refl h => exact .refl (h.weak' hO W)
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF h₁ h₂ h₃ h₄ h₅
  | appDF h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    exact .appDF (h₁.weak' hO W) (h₂.weak' hO W)
      (h₃.weak' hO W) (h₄.weak' hO W) (ih₁ W) (ih₂ W)
  | lamDF h₁ h₂ _ ih =>
    exact .lamDF (h₁.weak' hO W) (h₂.weak' hO W) (ih W.cons)
  | forallEDF h₁ _ h₃ _ ih₁ ih₂ =>
    exact .forallEDF (h₁.weak' hO W) (ih₁ W) (h₃.weak' hO W.cons) (ih₂ W.cons)
  | etaL h _ ih =>
    refine .etaL (h.weak' hO W) ?_
    simpa [lift_eq_lift', ← lift'_comp] using ih W.cons
  | etaR h _ ih =>
    refine .etaR (h.weak' hO W) ?_
    simpa [lift_eq_lift', ← lift'_comp] using ih W.cons
  | proofIrrel h₁ h₂ h₃ =>
    exact .proofIrrel (h₁.weak' hO W) (h₂.weak' hO W) (h₃.weak' hO W)

/-- Inserting binders preserves normal equality as a special case of renaming. -/
theorem NormalEq.weakN_of_ordered (hO : Ordered env) (W : Ctx.LiftN n k Γ Γ')
    (H : NormalEq env U Γ e₁ e₂) :
    NormalEq env U Γ' (e₁.liftN n k) (e₂.liftN n k) := by
  simpa only [lift'_consN_skipN] using H.weak'_of_ordered hO (Ctx.liftN_iff_lift'.1 W)

end Lean4Lean.VEnv
