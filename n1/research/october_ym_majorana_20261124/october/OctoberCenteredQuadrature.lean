-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.Loops.Fourier
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Lattice YM.Bloch YM.Laurent Finset MeasureTheory Filter
open scoped BigOperators Topology NNReal

/-- On the real section, integer reciprocal periods identify the same torus point. -/
private lemma veils_real (F : Momentum → ℂ)
    (periodic : ∀ (x : Corn Axis) (z : Cover), F (walk Axis x + reciprocal z) = F (walk Axis x))
    (x : Corn Axis) : veils F 0 (dress Axis x) = F (walk Axis x) := by
  let y := (fashion Axis (dress Axis x)).choose
  have eq : dress Axis x = dress Axis y := (fashion Axis (dress Axis x)).choose_spec.symm
  have coord (i : Axis) : ∃ j : ℤ, x i = y i + j := by
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp
      (show (x i : UnitAddCircle) = (y i : UnitAddCircle) from congr_fun eq i))
    simp only [zsmul_eq_mul,mul_one] at hj
    exact ⟨j,by linarith⟩
  choose z hz using coord
  change F (0 + walk Axis y) = _
  rw [zero_add,show walk Axis x = walk Axis y + reciprocal z by
    ext1 i
    simp only [walk,reciprocal,Pi.add_apply,hz,Complex.ofReal_add,Complex.ofReal_intCast,mul_add],
    periodic]

private lemma dress_add (x y : Corn Axis) : dress Axis (x+y) = dress Axis x + dress Axis y := by
  funext i
  exact map_add (QuotientAddGroup.mk' _) _ _

/-- Centering the real momentum cells cancels the linear Taylor term. The
    hypothesis measures the symmetric second difference in physical radians. -/
theorem centered_momentum_quadrature (n : Side) (F : Momentum → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (periodic : ∀ (x : Corn Axis) (z : Cover), F (walk Axis x + reciprocal z) = F (walk Axis x))
    (cont : Continuous (fun x : Corn Axis => F (axes x)))
    (central : ∀ x y : Corn Axis, ‖F (axes (x+y))+F (axes (x-y))-2*F (axes x)‖ ≤ M*‖y‖^2) :
    ‖shop n F-stock F‖ ≤ (M/2)*(Real.pi/n.val)^2 := by
  classical
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : 0 < (n.val : ℝ) := side_pos n
  let grid (p : Site n) : Rim Axis := fun i => ZMod.toAddCircle (p i)
  let rep (p : Site n) : Corn Axis := fun i => (lift p i : ℝ) / n.val
  have gr (p : Site n) : grid p = dress Axis (rep p) := by
    funext i
    change ZMod.toAddCircle (p i) = ↑((lift p i : ℝ) / n.val)
    rw [← ZMod.toAddCircle_intCast, lift, ZMod.coe_valMinAbs]
  have plus (p q : Site n) : grid (p+q) = grid p + grid q := by
    funext i
    exact map_add ZMod.toAddCircle _ _
  have physical (x : Corn Axis) : walk Axis x = axes (c • x) := by
    ext1 i
    simp [walk,axes,c]
  let f := veils F 0
  have evaluate (x : Corn Axis) : f (dress Axis x) = F (axes (c • x)) :=
    (veils_real F periodic x).trans (congr_arg F (physical x))
  have cf : Continuous f := by
    rw [(dressed Axis).continuous_iff]
    simpa only [Function.comp_def,evaluate] using cont.comp (show Continuous (fun x : Corn Axis => c • x) by fun_prop)
  have site (p : Site n) : f (grid p) = F (mon p) := by
    rw [gr,evaluate]
    apply congr_arg F
    ext1 i
    simp [mon,rep,axes,reciprocal,c,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  let avg (u : Rim Axis) := (cents n : ℂ)⁻¹ * ∑ p : Site n, f (u + grid p)
  have at_zero : avg 0 = shop n F := by simp [avg,shop,site]
  have cap : (cents n : ℂ) ≠ 0 := by exact_mod_cast (cents_pos (m:=n)).ne'
  have shifted (u : Rim Axis) (q : Site n) : avg (u + grid q) = avg u := by
    unfold avg
    congr 1
    have eq := Equiv.sum_comp (Equiv.addLeft q) (fun p => f (u + grid p))
    change (∑ i, f (u + grid (q+i))) = _ at eq
    simpa only [plus,add_assoc] using eq
  have integrable (p : Site n) : Integrable (fun u => f (u + grid p)) (globe Axis) :=
    (cf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg : Integrable avg (globe Axis) :=
    (integrable_finsetSum _ fun p _ => integrable p).const_mul _
  have haar : (∫ u, avg u ∂globe Axis) = stock F := by
    unfold avg
    rw [integral_const_mul,integral_finsetSum _ (fun p _ => integrable p)]
    simp_rw [integral_add_right_eq_self]
    have unweight : (∫ u, f u ∂globe Axis) = stock F := by
      change _ = ∫ u, UnitAddTorus.mFourier (- (0 : Axis → ℤ)) u • f u ∂globe Axis
      simp [UnitAddTorus.mFourier_zero]
    simp [unweight,cents] at cap ⊢
  have cavg : Continuous avg := continuous_const.mul (continuous_finsetSum _ fun p _ =>
    cf.comp (continuous_id.add continuous_const))
  have hneg : Integrable (fun u => avg (-u)) (globe Axis) :=
    (cavg.comp continuous_neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have within (u : Rim Axis) : ‖avg u+avg (-u)-2*avg 0‖ ≤ M*(Real.pi/n.val)^2 := by
    obtain ⟨x,rfl⟩ := fashion Axis u
    let z : Cover := fun i => round ((n.val : ℝ) * x i)
    let r : Corn Axis := fun i => x i - (z i : ℝ) / n.val
    have recenter : dress Axis x = dress Axis r + grid (wrap n z) := by
      funext i
      change ↑(x i) = (↑(r i) : UnitAddCircle) + ZMod.toAddCircle (z i : ZMod n.val)
      rw [ZMod.toAddCircle_intCast,← AddCircle.coe_add]
      congr 1
      simp [r]
    have radius : ‖r‖ ≤ (1/2 : ℝ) / n.val := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change |x i - (z i : ℝ) / n.val| ≤ _
      rw [show x i - (z i : ℝ) / n.val = ((n.val : ℝ) * x i - (z i : ℝ)) / n.val by field_simp, abs_div,abs_of_pos hn]
      exact div_le_div_of_nonneg_right (abs_sub_round _) hn.le
    have midneg : -(dress Axis r) = dress Axis (-r) := by
      funext i
      exact ((map_neg (QuotientAddGroup.mk' _) (r i))).symm
    have gridneg (q : Site n) : -(grid q) = grid (-q) := by
      funext i
      exact (map_neg ZMod.toAddCircle (q i)).symm
    rw [recenter,neg_add_rev,add_comm (-(grid _)),gridneg,shifted,shifted,midneg]
    have point (p : Site n) :
        ‖f (dress Axis r + grid p)+f (dress Axis (-r)+grid p)-2*f (grid p)‖ ≤ M*(Real.pi/n.val)^2 := by
      rw [gr,← dress_add,← dress_add,evaluate,evaluate,evaluate]
      simp only [smul_add,smul_neg]
      rw [add_comm (c • r),add_comm (-(c • r)),← sub_eq_add_neg]
      apply (central (c • rep p) (c • r)).trans
      apply mul_le_mul_of_nonneg_left _ hM
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact (mul_le_mul_of_nonneg_left radius hc.le).trans_eq (by dsimp [c]; ring)
    unfold avg
    simp only [zero_add]
    rw [← mul_add,show 2*((cents n:ℂ)⁻¹ * ∑ p, f (grid p)) =
      (cents n:ℂ)⁻¹ * (2*∑ p, f (grid p)) by ring,← mul_sub,
      ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (cents_pos (m:=n)).le]
    calc
      _ ≤ (cents n)⁻¹ * ∑ _ : Site n, (M*(Real.pi/n.val)^2) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun p _ => point p))
          (inv_nonneg.mpr cents_pos.le)
      _ = _ := by simp [cents]
  have combined : (∫ u, (avg u+avg (-u)-2*avg 0) ∂globe Axis) = 2*(stock F - avg 0) := by
    letI : (globe Axis).IsNegInvariant := by
      let m : Measure UnitAddCircle := AddCircle.haarAddCircle
      have single : MeasurePreserving Neg.neg m m := Measure.measurePreserving_neg AddCircle.haarAddCircle
      letI : SigmaFinite m := inferInstanceAs (SigmaFinite (AddCircle.haarAddCircle : Measure UnitAddCircle))
      exact ⟨(measurePreserving_pi (fun _ : Axis => m) (fun _ => m) (fun _ => single)).map_eq⟩
    have both : Integrable (fun u => avg u+avg (-u)) (globe Axis) := havg.add hneg
    rw [integral_sub both (integrable_const _),integral_add havg hneg,
      integral_neg_eq_self,haar,integral_const]
    simp; ring
  have bound := norm_integral_le_of_norm_le_const (μ:=globe Axis) (Eventually.of_forall within)
  rw [combined,norm_mul,norm_sub_rev,at_zero] at bound
  have cost : 2*‖shop n F-stock F‖ ≤ M*(Real.pi/n.val)^2 := by simpa using bound
  linarith only [cost]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.centered_momentum_quadrature
