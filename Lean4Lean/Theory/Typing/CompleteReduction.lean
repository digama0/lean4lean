import Lean4Lean.Theory.Typing.ParallelReduction

namespace Lean4Lean.VEnv

/-- A beta redex or an applicable registered pattern rule. -/
def NonNeutral (env : VEnv) (U : Nat)
    (Pat : (p : Pattern) → p.RHS × p.Check → Prop) (Γ : List VExpr) (e : VExpr) : Prop :=
  (∃ A e₁ e₂, e = .app (.lam A e₁) e₂) ∨
  (∃ p r m1 m2, Pat p r ∧ p.Matches e m1 m2 ∧ r.2.OK (IsDefEqU env U Γ) m1 m2)

/-- Complete parallel reduction with explicit parameters and the original eight rules. -/
inductive CParRed (env : VEnv) (U : Nat)
    (Pat : (p : Pattern) → p.RHS × p.Check → Prop) :
    List VExpr → VExpr → VExpr → Prop where
  | bvar : CParRed env U Pat Γ (.bvar i) (.bvar i)
  | sort : CParRed env U Pat Γ (.sort u) (.sort u)
  | const : ¬NonNeutral env U Pat Γ (.const c ls) → CParRed env U Pat Γ (.const c ls) (.const c ls)
  | app : ¬NonNeutral env U Pat Γ (.app f a) →
    CParRed env U Pat Γ f f' → CParRed env U Pat Γ a a' →
    CParRed env U Pat Γ (.app f a) (.app f' a')
  | lam : CParRed env U Pat Γ A A' → CParRed env U Pat (A::Γ) body body' →
    CParRed env U Pat Γ (.lam A body) (.lam A' body')
  | forallE : CParRed env U Pat Γ A A' → CParRed env U Pat (A::Γ) B B' →
    CParRed env U Pat Γ (.forallE A B) (.forallE A' B')
  | beta : CParRed env U Pat (A::Γ) e₁ e₁' → CParRed env U Pat Γ e₂ e₂' →
    CParRed env U Pat Γ (.app (.lam A e₁) e₂) (e₁'.inst e₂')
  | extra : Pat p r → p.Matches e m1 m2 → r.2.OK (IsDefEqU env U Γ) m1 m2 →
    (∀ a, CParRed env U Pat Γ (m2 a) (m2' a)) →
    CParRed env U Pat Γ e (r.1.apply m1 m2')

/-- Every complete parallel reduction is an ordinary parallel reduction. -/
theorem CParRed.toParRed (H : CParRed env U Pat Γ e e') : ParRed env U Pat Γ e e' := by
  induction H with
  | bvar => exact .bvar
  | sort => exact .sort
  | const => exact .const
  | app _ _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .beta ih₁ ih₂
  | extra hPat hMatch hCheck _ ih => exact .extra hPat hMatch hCheck ih

end Lean4Lean.VEnv
