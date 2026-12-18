import Lean4Lean.Theory.Typing.NormalEquality

namespace Lean4Lean.VEnv

/-- Normal equality is preserved by extension of the environment. -/
theorem NormalEq.mono {env env' : VEnv} (hEnv : env ≤ env')
    (H : NormalEq env U Γ e₁ e₂) : NormalEq env' U Γ e₁ e₂ := by
  induction H with
  | refl h => exact .refl (h.mono hEnv)
  | sortDF h₁ h₂ h₃ => exact .sortDF h₁ h₂ h₃
  | constDF h₁ h₂ h₃ h₄ h₅ => exact .constDF (hEnv.1 h₁) h₂ h₃ h₄ h₅
  | appDF h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    exact .appDF (h₁.mono hEnv) (h₂.mono hEnv) (h₃.mono hEnv) (h₄.mono hEnv) ih₁ ih₂
  | lamDF h₁ h₂ _ ih => exact .lamDF (h₁.mono hEnv) (h₂.mono hEnv) ih
  | forallEDF h₁ _ h₂ _ ih₁ ih₂ => exact .forallEDF (h₁.mono hEnv) ih₁ (h₂.mono hEnv) ih₂
  | etaL h _ ih => exact .etaL (h.mono hEnv) ih
  | etaR h _ ih => exact .etaR (h.mono hEnv) ih
  | proofIrrel h₁ h₂ h₃ => exact .proofIrrel (h₁.mono hEnv) (h₂.mono hEnv) (h₃.mono hEnv)

/-- Normal equality is preserved by well-formed universe instantiation. -/
theorem NormalEq.instL {env : VEnv} {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF U')
    (H : NormalEq env U Γ e₁ e₂) :
    NormalEq env U' (Γ.map (VExpr.instL ls)) (e₁.instL ls) (e₂.instL ls) := by
  induction H with
  | refl h => exact .refl (h.instL hls)
  | sortDF _ _ h =>
    exact .sortDF (VLevel.WF.inst hls) (VLevel.WF.inst hls) (VLevel.inst_congr_l h)
  | constDF h₁ h₂ h₃ h₄ h₅ =>
    exact .constDF h₁ (by simp [VLevel.WF.inst hls]) (by simp [VLevel.WF.inst hls])
      (by simp [h₄]) (by
        clear h₂ h₃ h₄
        induction h₅ with
        | nil => exact .nil
        | cons h _ ih => exact .cons (VLevel.inst_congr_l h) ih)
  | appDF h₁ h₂ h₃ h₄ _ _ ih₁ ih₂ =>
    exact .appDF (h₁.instL hls) (h₂.instL hls) (h₃.instL hls) (h₄.instL hls) ih₁ ih₂
  | lamDF h₁ h₂ _ ih => exact .lamDF (h₁.instL hls) (h₂.instL hls) ih
  | forallEDF h₁ _ h₂ _ ih₁ ih₂ => exact .forallEDF (h₁.instL hls) ih₁ (h₂.instL hls) ih₂
  | etaL h _ ih =>
    exact .etaL (h.instL hls) (by simpa only [VExpr.instL, VExpr.instL_liftN, List.map_cons] using ih)
  | etaR h _ ih =>
    exact .etaR (h.instL hls) (by simpa only [VExpr.instL, VExpr.instL_liftN, List.map_cons] using ih)
  | proofIrrel h₁ h₂ h₃ => exact .proofIrrel (h₁.instL hls) (h₂.instL hls) (h₃.instL hls)

end Lean4Lean.VEnv
