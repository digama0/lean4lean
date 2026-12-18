import Lean4Lean.Theory.Typing.Lemmas

namespace Lean4Lean.VEnv

/-- The original normal-equality relation, with explicit environment and universe
parameters. No declaration-history specification or rule registry is required. -/
inductive NormalEq (env : VEnv) (U : Nat) : List VExpr → VExpr → VExpr → Prop where
  | refl : env.HasType U Γ e A → NormalEq env U Γ e e
  | sortDF : l₁.WF U → l₂.WF U → l₁ ≈ l₂ → NormalEq env U Γ (.sort l₁) (.sort l₂)
  | constDF :
    env.constants c = some ci →
    (∀ l ∈ ls, l.WF U) → (∀ l ∈ ls', l.WF U) →
    ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ls' →
    NormalEq env U Γ (.const c ls) (.const c ls')
  | appDF :
    env.HasType U Γ f₁ (.forallE A B) → env.HasType U Γ f₂ (.forallE A B) →
    env.HasType U Γ a₁ A → env.HasType U Γ a₂ A →
    NormalEq env U Γ f₁ f₂ → NormalEq env U Γ a₁ a₂ →
    NormalEq env U Γ (.app f₁ a₁) (.app f₂ a₂)
  | lamDF :
    env.IsDefEq U Γ A A₁ (.sort u) → env.IsDefEq U Γ A A₂ (.sort u) →
    NormalEq env U (A::Γ) body₁ body₂ →
    NormalEq env U Γ (.lam A₁ body₁) (.lam A₂ body₂)
  | forallEDF :
    env.IsDefEq U Γ A A₁ (.sort u) → NormalEq env U Γ A₁ A₂ →
    env.HasType U (A::Γ) B₁ (.sort v) → NormalEq env U (A::Γ) B₁ B₂ →
    NormalEq env U Γ (.forallE A₁ B₁) (.forallE A₂ B₂)
  | etaL :
    env.HasType U Γ e' (.forallE A B) →
    NormalEq env U (A::Γ) e (.app e'.lift (.bvar 0)) →
    NormalEq env U Γ (.lam A e) e'
  | etaR :
    env.HasType U Γ e' (.forallE A B) →
    NormalEq env U (A::Γ) (.app e'.lift (.bvar 0)) e →
    NormalEq env U Γ e' (.lam A e)
  | proofIrrel :
    env.HasType U Γ p (.sort .zero) → env.HasType U Γ h p → env.HasType U Γ h' p →
    NormalEq env U Γ h h'

end Lean4Lean.VEnv
