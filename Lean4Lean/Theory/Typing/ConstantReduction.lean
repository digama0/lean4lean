import Lean4Lean.Theory.Typing.Generation
import Lean4Lean.Theory.VDecl

namespace Lean4Lean.VEnv

variable {env : VEnv} {U : Nat} {v : VDefVal}

/-- A registered constant equation whose type and universe arity agree with the
constant declaration holds at every type of that constant instance. The source typing
provides the universe well-formedness and arity checks required by `extra`. -/
theorem IsDefEq.const_extra (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (hci : env.constants c = some ci) (hdf : env.defeqs df)
    (hu : df.uvars = ci.uvars) (ht : df.type = ci.type)
    (hl : df.lhs.instL ls = .const c ls)
    (H : env.HasType U Γ (.const c ls) V) :
    env.IsDefEq U Γ (.const c ls) (df.rhs.instL ls) V := by
  obtain ⟨hls, hlen, hcast⟩ := H.const_typeConvChain_of_lookup hO hΓ hci
  apply hcast.convert
  simpa only [ht, hl] using
    (IsDefEq.extra hdf hls (hlen.trans hu.symm) :
      env.IsDefEq U Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls))

/-- Registered unfolding of a declared constant preserves its original requested type. -/
theorem HasType.const_extra (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (hci : env.constants c = some ci) (hdf : env.defeqs df)
    (hu : df.uvars = ci.uvars) (ht : df.type = ci.type)
    (hl : df.lhs.instL ls = .const c ls)
    (H : env.HasType U Γ (.const c ls) V) :
    env.HasType U Γ (df.rhs.instL ls) V :=
  (IsDefEq.const_extra hO hΓ hci hdf hu ht hl H).hasType.2

/-- Unfolding an actual registered definition preserves equality at the requested type
of its constant instance. The source typing supplies all universe-instance checks. -/
theorem IsDefEq.unfold_const (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (hc : env.constants v.name = some v.toVConstant) (hv : env.defeqs v.toDefEq)
    (H : env.HasType U Γ (.const v.name ls) V) :
    env.IsDefEq U Γ (.const v.name ls) (v.value.instL ls) V := by
  obtain ⟨_, hlen, _⟩ := H.const_typeConvChain_of_lookup hO hΓ hc
  have hl : v.toDefEq.lhs.instL ls = .const v.name ls := by
    simp only [VDefVal.toDefEq, VExpr.instL, VLevel.inst_map_id hlen]
  exact IsDefEq.const_extra hO hΓ hc hv rfl rfl hl H

/-- Unfolding a registered definition preserves the constant instance's original type. -/
theorem HasType.unfold_const (hO : Ordered env) (hΓ : OnCtx Γ (env.IsType U))
    (hc : env.constants v.name = some v.toVConstant) (hv : env.defeqs v.toDefEq)
    (H : env.HasType U Γ (.const v.name ls) V) :
    env.HasType U Γ (v.value.instL ls) V :=
  (IsDefEq.unfold_const hO hΓ hc hv H).hasType.2

end Lean4Lean.VEnv
