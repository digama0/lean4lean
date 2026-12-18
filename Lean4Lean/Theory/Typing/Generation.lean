import Lean4Lean.Theory.Typing.Strong

namespace Lean4Lean.VEnv

variable {env : VEnv} {U : Nat}

/-- Strip a typing derivation's outer conversion rules while retaining a conversion
that acts on arbitrary typed equalities at the structural type. -/
theorem HasTypeStrong.to_core_eq (H : env.HasTypeStrong U Γ e A true) :
    ∃ B, env.HasTypeStrong U Γ e B false ∧
      ∀ {e₁ e₂}, env.IsDefEq U Γ e₁ e₂ B → env.IsDefEq U Γ e₁ e₂ A := by
  generalize hb : true = b at H
  induction H with cases hb
  | base h => exact ⟨_, h, fun h => h⟩
  | defeq _ hAB _ _ _ _ _ ih =>
    obtain ⟨_, hcore, hcast⟩ := ih rfl
    exact ⟨_, hcore, fun h => .defeqDF hAB.defeq (hcast h)⟩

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

end Lean4Lean.VEnv
