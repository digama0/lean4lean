import Lean4Lean.Theory.Typing.TypeConversion

namespace Lean4Lean.VEnv

variable {env : VEnv} {U : Nat}

/-- Strip a typing derivation's outer conversion rules while retaining their finite
chain of typed type conversions. The universes of the edges need not agree. -/
theorem HasTypeStrong.to_core_chain (H : env.HasTypeStrong U Γ e A true) :
    ∃ B, env.HasTypeStrong U Γ e B false ∧ TypeConvChain env U Γ B A := by
  generalize hb : true = b at H
  induction H with cases hb
  | base h => exact ⟨_, h, .rfl⟩
  | defeq _ hAB _ _ _ _ _ ih =>
    obtain ⟨_, hcore, hchain⟩ := ih rfl
    exact ⟨_, hcore, .tail hchain ⟨_, hAB.defeq⟩⟩

/-- Strip a typing derivation's outer conversion rules while retaining a conversion
that acts on arbitrary typed equalities at the structural type. -/
theorem HasTypeStrong.to_core_eq (H : env.HasTypeStrong U Γ e A true) :
    ∃ B, env.HasTypeStrong U Γ e B false ∧
      ∀ {e₁ e₂}, env.IsDefEq U Γ e₁ e₂ B → env.IsDefEq U Γ e₁ e₂ A := by
  obtain ⟨_, hcore, hchain⟩ := H.to_core_chain
  exact ⟨_, hcore, fun h => hchain.convert h⟩

/-- Application generation with its original result conversion retained. The generated
function and argument types support congruence at the requested result type. -/
theorem HasType.app_congr_inv (henv : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.app f a) V) :
    ∃ A B, env.HasType U Γ f (.forallE A B) ∧ env.HasType U Γ a A ∧
      ∀ {f' a'}, env.IsDefEq U Γ f f' (.forallE A B) → env.IsDefEq U Γ a a' A →
        env.IsDefEq U Γ (.app f a) (.app f' a') V := by
  obtain ⟨_, hcore, hcast⟩ := ((H.strong henv hΓ).hasType'.1).to_core_eq
  let .app _ _ _ _ _ hf ha _ := hcore
  exact ⟨_, _, hf.hasType, ha.hasType, fun hf ha => hcast (.appDF hf ha)⟩

/-- Lambda generation with its original result conversion retained. Domain and body
congruence can therefore be checked at the requested result type. -/
theorem HasType.lam_congr_inv (henv : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.lam A body) V) :
    ∃ u B, env.HasType U Γ A (.sort u) ∧ env.HasType U (A::Γ) body B ∧
      ∀ {A' body'}, env.IsDefEq U Γ A A' (.sort u) →
        env.IsDefEq U (A::Γ) body body' B →
        env.IsDefEq U Γ (.lam A body) (.lam A' body') V := by
  obtain ⟨_, hcore, hcast⟩ := ((H.strong henv hΓ).hasType'.1).to_core_eq
  let .lam _ _ hA _ hb _ := hcore
  exact ⟨_, _, hA.hasType, hb.hasType, fun hA hb => hcast (.lamDF hA hb)⟩

/-- Dependent-function generation retaining conversion to the original result type.
Domain and codomain congruence can be combined without a typing-uniqueness premise. -/
theorem HasType.forallE_congr_inv (henv : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.forallE A B) V) :
    ∃ u v, env.HasType U Γ A (.sort u) ∧ env.HasType U (A::Γ) B (.sort v) ∧
      ∀ {A' B'}, env.IsDefEq U Γ A A' (.sort u) →
        env.IsDefEq U (A::Γ) B B' (.sort v) →
        env.IsDefEq U Γ (.forallE A B) (.forallE A' B') V := by
  obtain ⟨_, hcore, hcast⟩ := ((H.strong henv hΓ).hasType'.1).to_core_eq
  let .forallE _ _ hA hB := hcore
  exact ⟨_, _, hA.hasType, hB.hasType, fun hA hB => hcast (.forallEDF hA hB)⟩

end Lean4Lean.VEnv
