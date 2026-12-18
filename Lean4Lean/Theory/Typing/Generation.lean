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

/-- Bound-variable generation retains the conversion chain from the type stored by
its context lookup to the requested result type. -/
theorem HasType.bvar_typeConvChain (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.bvar i) V) :
    ∃ A, Lookup Γ i A ∧ TypeConvChain env U Γ A V := by
  obtain ⟨_, hcore, hchain⟩ := ((H.strong hO hΓ).hasType'.1).to_core_chain
  let .bvar hlookup _ _ := hcore
  exact ⟨_, hlookup, hchain⟩

/-- A supplied lookup fixes the initial type of a bound-variable conversion chain.
Only syntactic lookup uniqueness is needed. -/
theorem HasType.bvar_typeConvChain_of_lookup (hO : Ordered env)
    (hΓ : OnCtx Γ (env.IsType U)) (hlookup : Lookup Γ i A)
    (H : env.HasType U Γ (.bvar i) V) : TypeConvChain env U Γ A V := by
  obtain ⟨_, hlookup', hchain⟩ := H.bvar_typeConvChain hO hΓ
  exact hlookup.uniq hlookup' ▸ hchain

/-- Sort generation retains a conversion chain from the canonical successor sort,
including any equivalent universe chosen by structural typing. -/
theorem HasType.sort_typeConvChain (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.sort l) V) :
    l.WF U ∧ TypeConvChain env U Γ (.sort (.succ l)) V := by
  obtain ⟨_, hcore, hchain⟩ := ((H.strong hO hΓ).hasType'.1).to_core_chain
  let .sort' hl hl' hEq := hcore
  have hSucc : env.IsDefEq U Γ (.sort (.succ l)) (.sort (.succ _))
      (.sort (.succ (.succ l))) := .sortDF hl hl' (VLevel.succ_congr hEq)
  exact ⟨hl, hSucc.typeConvChain.trans hchain⟩

/-- A constant's typing retains its declaration, universe arguments, and the finite
conversion chain from its instantiated declared type to the requested type. -/
theorem HasType.const_typeConvChain (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.HasType U Γ (.const c ls) V) :
    ∃ ci, env.constants c = some ci ∧ (∀ l ∈ ls, l.WF U) ∧
      ls.length = ci.uvars ∧ TypeConvChain env U Γ (ci.type.instL ls) V := by
  obtain ⟨_, hcore, hchain⟩ := ((H.strong hO hΓ).hasType'.1).to_core_chain
  let .const hci hls hlen _ _ _ := hcore
  exact ⟨_, hci, hls, hlen, hchain⟩

/-- Fix the declaration returned by constant generation using a known lookup. This
uses uniqueness of a map lookup, not uniqueness of typing. -/
theorem HasType.const_typeConvChain_of_lookup (hO : Ordered env)
    (hΓ : OnCtx Γ (env.IsType U)) (hci : env.constants c = some ci)
    (H : env.HasType U Γ (.const c ls) V) :
    (∀ l ∈ ls, l.WF U) ∧ ls.length = ci.uvars ∧
      TypeConvChain env U Γ (ci.type.instL ls) V := by
  obtain ⟨ci', hci', hls, hlen, hchain⟩ := H.const_typeConvChain hO hΓ
  cases Option.some.inj (hci'.symm.trans hci)
  exact ⟨hls, hlen, hchain⟩

/-- Recast equality of sorts at a canonical sort, without typing uniqueness. -/
theorem IsDefEqU.sort_typeConvChain (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.IsDefEqU U Γ (.sort u) (.sort v)) :
    TypeConvChain env U Γ (.sort u) (.sort v) := by
  obtain ⟨_, H⟩ := H
  obtain ⟨_, hchain⟩ := H.hasType.1.sort_typeConvChain hO hΓ
  exact (hchain.symm.convert H).typeConvChain

/-- Equality of dependent function types yields a finite chain at a canonical sort.
The source domain and codomain retain their own typing universes. -/
theorem IsDefEqU.forallE_typeConvChain (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (H : env.IsDefEqU U Γ (.forallE A B) (.forallE A' B')) :
    ∃ u v, env.HasType U Γ A (.sort u) ∧ env.HasType U (A::Γ) B (.sort v) ∧
      TypeConvChain env U Γ (.forallE A B) (.forallE A' B') := by
  obtain ⟨_, H⟩ := H
  obtain ⟨_, hcore, hchain⟩ := ((H.strong hO hΓ).hasType'.1).to_core_chain
  let .forallE _ _ hA hB := hcore
  exact ⟨_, _, hA.hasType, hB.hasType, (hchain.symm.convert H).typeConvChain⟩

end Lean4Lean.VEnv
