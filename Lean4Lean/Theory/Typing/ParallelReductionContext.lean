import Lean4Lean.Theory.Typing.ParallelReduction

namespace Lean4Lean

/-- Context conversion transports every checked equation under an arbitrary prefix. -/
theorem Pattern.Check.OK.defeqDFC'_of_ordered (hO : VEnv.Ordered env)
    (W : VEnv.IsDefEqCtx env U Γ₀ Γ₁ Γ₂) {p : Pattern} (ck : p.Check) {m1 m2}
    (H : ck.OK (VEnv.IsDefEqU env U (Δ ++ Γ₁)) m1 m2) :
    ck.OK (VEnv.IsDefEqU env U (Δ ++ Γ₂)) m1 m2 := by
  exact H.map fun _ _ ⟨A, h⟩ => ⟨A, h.defeqDFC' hO W⟩

namespace VEnv

/-- Context conversion preserves all parallel-reduction rules under an unchanged
prefix. Binder domains need no typing premise. -/
theorem ParRed.defeqDFC'_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : ParRed env U Pat (Δ ++ Γ₁) e e') :
    ParRed env U Pat (Δ ++ Γ₂) e e' := by
  generalize hΓ : Δ ++ Γ₁ = Γ at H
  induction H generalizing Δ with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hΓ) (ih₂ hΓ)
  | lam _ _ ih₁ ih₂ =>
    exact .lam (ih₁ hΓ) (ih₂ (Δ := _ :: Δ) (by simp [hΓ]))
  | forallE _ _ ih₁ ih₂ =>
    exact .forallE (ih₁ hΓ) (ih₂ (Δ := _ :: Δ) (by simp [hΓ]))
  | beta _ _ ih₁ ih₂ =>
    exact .beta (ih₁ (Δ := _ :: Δ) (by simp [hΓ])) (ih₂ hΓ)
  | extra hRule hMatch hCheck _ ih =>
    cases hΓ
    exact .extra hRule hMatch (hCheck.defeqDFC'_of_ordered hO W _) (fun a => ih a rfl)

/-- Context conversion preserves a parallel-reduction step without a prefix. -/
theorem ParRed.defeqDFC_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : ParRed env U Pat Γ₁ e e') :
    ParRed env U Pat Γ₂ e e' :=
  ParRed.defeqDFC'_of_ordered (Δ := []) hO W H

/-- Context conversion preserves finite parallel reductions under any prefix. -/
theorem ParRedS.defeqDFC'_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : ParRedS env U Pat (Δ ++ Γ₁) e e') :
    ParRedS env U Pat (Δ ++ Γ₂) e e' := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (ParRed.defeqDFC'_of_ordered hO W h)

/-- Context conversion preserves finite parallel reductions without a prefix. -/
theorem ParRedS.defeqDFC_of_ordered (hO : Ordered env)
    (W : IsDefEqCtx env U Γ₀ Γ₁ Γ₂) (H : ParRedS env U Pat Γ₁ e e') :
    ParRedS env U Pat Γ₂ e e' :=
  ParRedS.defeqDFC'_of_ordered (Δ := []) hO W H

end VEnv
end Lean4Lean
