import Lean4Lean.Theory.Typing.ParallelReduction

namespace Lean4Lean
open VExpr

/-- General context renaming preserves the equations checked by a pattern rule. -/
theorem Pattern.Check.OK.weak'_of_ordered (hO : VEnv.Ordered env)
    (W : Ctx.Lift' ρ Γ Γ') {p : Pattern} (ck : p.Check) {m1 m2}
    (H : ck.OK (VEnv.IsDefEqU env U Γ) m1 m2) :
    ck.OK (VEnv.IsDefEqU env U Γ') m1 (fun x => (m2 x).lift' ρ) := by
  refine H.map fun a b h => ?_
  simp only [← Pattern.RHS.lift'_apply]
  exact h.weak' hO W

namespace VEnv

/-- Every parallel-reduction rule is preserved by a general context renaming.
The environment and registered rules are unchanged. -/
theorem ParRed.weak' (hO : Ordered env) (W : Ctx.Lift' ρ Γ Γ')
    (H : ParRed env U Pat Γ e₁ e₂) :
    ParRed env U Pat Γ' (e₁.lift' ρ) (e₂.lift' ρ) := by
  induction H generalizing ρ Γ' with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih₁ ih₂ => exact .app (ih₁ W) (ih₂ W)
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ W) (ih₂ W.cons)
  | forallE _ _ ih₁ ih₂ => exact .forallE (ih₁ W) (ih₂ W.cons)
  | beta _ _ ih₁ ih₂ =>
    simp only [lift', lift'_inst_hi]
    exact .beta (ih₁ W.cons) (ih₂ W)
  | extra hPat hMatch hCheck _ ih =>
    rw [Pattern.RHS.lift'_apply]
    refine .extra hPat (Pattern.matches_lift'.2 ⟨_, hMatch, funext_iff.1 rfl⟩)
      (hCheck.weak'_of_ordered hO W _) (fun a => ih _ W)

/-- General context renaming preserves any finite sequence of parallel steps. -/
theorem ParRedS.weak' (hO : Ordered env) (W : Ctx.Lift' ρ Γ Γ')
    (H : ParRedS env U Pat Γ e₁ e₂) :
    ParRedS env U Pat Γ' (e₁.lift' ρ) (e₂.lift' ρ) := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (h.weak' hO W)

end VEnv
end Lean4Lean
