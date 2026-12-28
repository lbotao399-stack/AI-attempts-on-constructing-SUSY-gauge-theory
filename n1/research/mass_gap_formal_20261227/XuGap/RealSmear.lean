import XuGap.WardWords

/-!
# Linear testing of the real components on the smooth domain

Only compactly supported tests are ever paired with the point fields.
The algebraic extension is used to apply the hook calculus whose
differentiations include noncompact auxiliary functions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)

def compactHooks : Submodule ℝ HookFn where
  carrier := {f | HasCompactSupport f.val}
  zero_mem' := HasCompactSupport.zero
  add_mem' := fun {f g} (hf : HasCompactSupport f.val) (hg : HasCompactSupport g.val) =>
    hf.add hg
  smul_mem' := fun r f (hf : HasCompactSupport f.val) =>
    hf.comp_left (g := fun x => r • x) (smul_zero _)

omit [CompleteSpace H] in
theorem core_operator_ext {V : Submodule ℂ H} {A B : Module.End ℂ V}
    (h : ∀ u v : V, ⟪(u : H),(A v : H)⟫_ℂ = ⟪(u : H),(B v : H)⟫_ℂ) :
    A = B := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (h (A v - B v) v)

def ContinuumFields.realOperator (i : ι) (f : compactHooks) : Module.End ℂ R.smooth :=
  (F.smear i (realSpaceTest f.val f.property)).act

theorem ContinuumFields.real_sample (i : ι) (f : compactHooks) (u v : R.smooth) :
    ⟪(u : H),(F.realOperator i f v : H)⟫_ℂ =
      ∫ x, (f.val.val x : ℂ) * (F.form i).read x u v :=
  F.sample i _ (realSpaceTest_compact _ _) u v

theorem ContinuumFields.real_integrable (i : ι) (f : compactHooks) (u v : R.smooth) :
    Integrable (fun x => (f.val.val x : ℂ) * (F.form i).read x u v) := by
  have h : Continuous (fun x => (f.val.val x : ℂ)) :=
    Complex.continuous_ofReal.comp (hook_smooth _).continuous
  exact (h.mul ((F.form i).continuous u v)).integrable_of_hasCompactSupport
    (realSpaceTest_compact f.val f.property).mul_right

def ContinuumFields.compactOperator (i : ι) :
    compactHooks →ₗ[ℝ] Module.End ℂ R.smooth where
  toFun := F.realOperator i
  map_add' f g := by
    apply core_operator_ext
    intro u v
    rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right]
    rw [F.real_sample,F.real_sample,F.real_sample,← integral_add
      (F.real_integrable i f u v) (F.real_integrable i g u v)]
    apply integral_congr_ae
    filter_upwards with x
    change (↑(f.val.val x + g.val.val x) : ℂ) * _ = _
    rw [Complex.ofReal_add,add_mul]
  map_smul' r f := by
    apply core_operator_ext
    intro u v
    change ⟪(u : H),(F.realOperator i (r • f) v : H)⟫_ℂ =
      ⟪(u : H),r • (F.realOperator i f v : H)⟫_ℂ
    rw [← Complex.coe_smul r (F.realOperator i f v : H),inner_smul_right,F.real_sample,F.real_sample,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change (↑(r * f.val.val x) : ℂ) * _ = _
    rw [Complex.ofReal_mul,mul_assoc]

def ContinuumFields.hookOperator (i : ι) :
    HookFn →ₗ[ℝ] Module.End ℂ R.smooth :=
  (F.compactOperator i).exists_extend.choose

theorem ContinuumFields.hook_compact (i : ι) (f : HookFn)
    (hf : HasCompactSupport f.val) :
    F.hookOperator i f = (F.smear i (realSpaceTest f hf)).act :=
  DFunLike.congr_fun (F.compactOperator i).exists_extend.choose_spec
    (⟨f,hf⟩ : compactHooks)

theorem ContinuumFields.hook_sample (i : ι) (f : HookFn)
    (hf : HasCompactSupport f.val) (u v : R.smooth) :
    ⟪(u : H),(F.hookOperator i f v : H)⟫_ℂ =
      ∫ x, (f.val x : ℂ) * (F.form i).read x u v := by
  rw [F.hook_compact i f hf]
  exact F.sample _ _ (realSpaceTest_compact _ _) _ _

#print axioms XuGap.core_operator_ext
#print axioms XuGap.ContinuumFields.real_sample
#print axioms XuGap.ContinuumFields.real_integrable
#print axioms XuGap.ContinuumFields.hook_compact
#print axioms XuGap.ContinuumFields.hook_sample

end XuGap
