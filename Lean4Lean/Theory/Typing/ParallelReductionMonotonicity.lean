import Lean4Lean.Theory.Typing.ParallelReduction

namespace Lean4Lean.VEnv

variable {env env' : VEnv} {U : Nat}
  {Pat Pat' : (p : Pattern) → p.RHS × p.Check → Prop}

/-- Extending the environment and rule registry preserves every parallel-reduction rule.
No declaration-history or typing assumption is required. -/
theorem ParRed.mono (hEnv : env ≤ env') (hPat : ∀ {p r}, Pat p r → Pat' p r)
    (H : ParRed env U Pat Γ e e') : ParRed env' U Pat' Γ e e' := by
  induction H with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂
  | extra hRule hMatch hCheck _ ih =>
    exact .extra (hPat hRule) hMatch (hCheck.map fun _ _ h => h.mono hEnv) ih

/-- The same extension preserves finite sequences of parallel-reduction steps. -/
theorem ParRedS.mono (hEnv : env ≤ env') (hPat : ∀ {p r}, Pat p r → Pat' p r)
    (H : ParRedS env U Pat Γ e e') : ParRedS env' U Pat' Γ e e' := by
  induction H with
  | rfl => exact .rfl
  | tail _ h ih => exact .tail ih (ParRed.mono hEnv hPat h)

end Lean4Lean.VEnv
