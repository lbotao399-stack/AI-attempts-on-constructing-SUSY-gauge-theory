import XuGap.HookTrace

/-!
# A single scale profile

Dilating the quadratic potential by R² and pulling it back by 1/R
leaves no factor of R in either w or C. The same applies after
multiplication by a similarly pulled back spatial cutoff.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookScale (R : ℝ) : HookFn →ₐ[ℝ] HookFn where
  toFun f := ⟨fun x => f.val (R⁻¹ • x),
    (hook_smooth f).comp (contDiff_const.smul contDiff_id)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem hookD_scale (R : ℝ) (i : HookIdx) (f : HookFn) :
    hookD i (hookScale R f) = R⁻¹ • hookScale R (hookD i f) := by
  let T : Momentum →L[ℝ] Momentum := R⁻¹ • ContinuousLinearMap.id ℝ Momentum
  ext x
  change fderiv ℝ (f.val ∘ T) x (hookUnit i) = R⁻¹ • fderiv ℝ f.val (T x) (hookUnit i)
  rw [fderiv_comp x (hook_diff f _) (T.differentiable x), T.fderiv,
    ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ f.val (T x)) R⁻¹ (hookUnit i)

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
  (D : TestDerivatives M) (v : HookIdx → M) (s : M →ₗ[ℝ] M)
  {R : ℝ} (hr : 0 < R) (scale : ∀ i f, D.d i (s f) = R⁻¹ • s (D.d i f))

include hr scale in
theorem TestDerivatives.pull_curl (i j : HookIdx) :
    D.curl (fun n => R^2 • s (v n)) i j = R • s (D.curl v i j) := by
  have e : R^2 * R⁻¹ = R := by field_simp; ring
  simp only [TestDerivatives.curl,map_smul,scale,smul_smul,e,map_sub,smul_sub]

include hr scale in
theorem TestDerivatives.pull_slope (i j k : HookIdx) :
    D.d k (D.curl (fun n => R^2 • s (v n)) i j) = s (D.d k (D.curl v i j)) := by
  rw [D.pull_curl v s hr scale,map_smul,scale,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

include hr scale in
theorem TestDerivatives.pull_w (j : HookIdx) :
    D.w (fun n => R^2 • s (v n)) j = s (D.w v j) := by
  simp only [TestDerivatives.w,D.pull_slope v s hr scale,map_sum,map_smul]

include hr scale in
theorem TestDerivatives.pull_C (i j k : HookIdx) :
    D.C (fun n => R^2 • s (v n)) i j k = s (D.C v i j k) := by
  simp only [TestDerivatives.C,D.pull_slope v s hr scale,D.pull_w v s hr scale,
    map_add,map_sub,map_smul]

#print axioms XuGap.hookD_scale
#print axioms XuGap.TestDerivatives.pull_curl
#print axioms XuGap.TestDerivatives.pull_slope
#print axioms XuGap.TestDerivatives.pull_w
#print axioms XuGap.TestDerivatives.pull_C

end XuGap
