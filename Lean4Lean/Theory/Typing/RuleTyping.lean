import Lean4Lean.Theory.Typing.Pattern
import Lean4Lean.Theory.Typing.ConstantReduction

namespace Lean4Lean.VEnv

/-- Every checked registered rule instance is equal to its right-hand side at the
original type of its left-hand side. Only well-formed local contexts are required. -/
def TypedRuleSound (env : VEnv) (U : Nat)
    (Pat : (p : Pattern) → p.RHS × p.Check → Prop) : Prop :=
  ∀ {p r Γ e m1 m2 A}, OnCtx Γ (env.IsType U) → Pat p r → p.Matches e m1 m2 →
    env.HasType U Γ e A → r.2.OK (IsDefEqU env U Γ) m1 m2 →
    env.IsDefEq U Γ e (r.1.apply m1 m2) A

/-- The existing pattern registry instantiated with actual registered definitions.
The fixed RHS may be any closed expression, including a lambda. -/
inductive DefinitionRule (env : VEnv) : (p : Pattern) → p.RHS × p.Check → Prop where
  | intro (v : VDefVal) (hc : env.constants v.name = some v.toVConstant)
      (hv : env.defeqs v.toDefEq) (hClosed : v.value.Closed) :
      DefinitionRule env (.const v.name) (.fixed v.value hClosed, .true)

variable {env : VEnv} {U : Nat}

/-- Ordered declaration history supplies the fixed RHS's closure certificate. -/
theorem DefinitionRule.of_registered (hO : Ordered env) (v : VDefVal)
    (hc : env.constants v.name = some v.toVConstant) (hv : env.defeqs v.toDefEq) :
    ∃ hClosed, DefinitionRule env (.const v.name) (.fixed v.value hClosed, .true) :=
  ⟨(hO.closed.2 hv).2.1, .intro v hc hv _⟩

/-- Every registered definition rule is sound at the source's requested type, without
assuming typing coherence or dependent-function injectivity. -/
theorem DefinitionRule.typed (hO : Ordered env) : TypedRuleSound env U (DefinitionRule env) := by
  intro p r Γ e m1 m2 A hΓ hPat hMatch he _
  cases hPat with
  | intro v hc hv hClosed =>
    cases hMatch
    exact IsDefEq.unfold_const hO hΓ hc hv he

end Lean4Lean.VEnv
