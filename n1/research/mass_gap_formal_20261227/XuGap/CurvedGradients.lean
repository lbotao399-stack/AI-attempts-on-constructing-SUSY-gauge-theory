import XuGap.ModulusResidual

/-!
# All four discrete gradients at small curvature

The nonflat error has the scale of the plaquette in the squared
inequality. Thus an O(a) residual and O(a²) commutators give an
O(a) bound on the first differences.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] (F : SpinTransport S)
local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem SpinTransport.all_gradients (v : SpinSpace S) :
    ∑ i, ‖opS (1-F.step i) v‖ ^ 2 =
      2 * (‖v‖ ^ 2 + realForm v F.negativeWilson) := by
  have hn : realForm v (-1) = -(‖v‖^2) := by
    rw [realForm,map_neg,map_one,ContinuousLinearMap.neg_apply,ContinuousLinearMap.one_apply,
      inner_neg_right,Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) v)
  simp only [SpinTransport.negativeWilson,Fin.sum_univ_four,realForm_add,hn,
    F.real_direction,F.real_second]
  ring

variable [Nonempty S] {e : ℝ}

theorem SpinTransport.near_floor (he : 0 ≤ e)
    (h : ∀ i j, i ≠ j → exchangeBound (F.step i) (F.step j) e)
    {r : ℝ} (hr : r ∈ spectrum ℝ F.kernel) : 1-30*e ≤ |r| := by
  by_cases ht : 1 ≤ |r|
  · linarith
  exact (F.kernel_spectral h hr).trans (by nlinarith [abs_nonneg r,sq_abs r])

theorem SpinTransport.gradient_bound (he : 0 ≤ e) (ht : e ≤ 1/60)
    (h : ∀ i j, i ≠ j → exchangeBound (F.step i) (F.step j) e)
    (v : SpinSpace S) :
    ∑ i, ‖opS (1-F.step i) v‖ ^ 2 ≤
      60*e*‖v‖^2 + 28*‖opS F.halfOverlap v‖^2 := by
  have hg : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1/2 ≤ r^2 :=
    fun {_} hr => (by linarith only [ht] : (1:ℝ)/2 ≤ 1-30*e).trans (F.kernel_spectral h hr)
  have hu := F.polar_unitary hg
  have hl := absolute_floor F.kernel_star (F.near_floor he h) v
  have hr := absolute_floor F.kernel_star (F.near_floor he h) (opS (star F.polarStep) v)
  rw [spin_unitary_isometry (unitary_star_mem_block hu)] at hr
  have hk := realForm_upper (opS (1 + star F.polarStep) v) _ (F.modulus_norm hg)
  rw [polar_form_expand v _ _ IsSelfAdjoint.cfc,unitary_adjoint_sum v hu,← F.polar_factor hg] at hk
  rw [F.all_gradients,SpinTransport.halfOverlap]
  linarith only [hl,hr,hk]

end XuGap

#print axioms XuGap.SpinTransport.all_gradients
#print axioms XuGap.SpinTransport.near_floor
#print axioms XuGap.SpinTransport.gradient_bound
