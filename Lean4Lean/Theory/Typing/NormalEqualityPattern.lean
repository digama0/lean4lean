import Lean4Lean.Theory.Typing.NormalEquality
import Lean4Lean.Theory.Typing.PatternTypedCongruence

namespace Lean4Lean.VEnv

/-- Typed variable equalities supply the target typings required by normal-equality
application congruence. No global typing-coherence or injectivity premise is needed. -/
theorem NormalEq.apply_pat_typed (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    {p : Pattern} (r : p.RHS) {m1 : List VLevel} {m2 m2' : p.Path → VExpr}
    (ihN : ∀ a A, env.HasType U Γ (m2 a) A → NormalEq env U Γ (m2 a) (m2' a))
    (ihEq : ∀ a A, env.HasType U Γ (m2 a) A → env.IsDefEq U Γ (m2 a) (m2' a) A)
    (H : env.HasType U Γ (r.apply m1 m2) V) :
    NormalEq env U Γ (r.apply m1 m2) (r.apply m1 m2') := by
  induction r generalizing V with
  | fixed c hc => exact .refl H
  | var a => exact ihN a V H
  | app f a ih₁ ih₂ =>
    obtain ⟨A, B, hf, ha, _⟩ := H.app_congr_inv hO hΓ
    exact .appDF hf (IsDefEq.apply_pat_typed hO hΓ f ihEq hf).hasType.2
      ha (IsDefEq.apply_pat_typed hO hΓ a ihEq ha).hasType.2 (ih₁ hf) (ih₂ ha)

end Lean4Lean.VEnv
