import ExactContacts.HaarCube
import WideHaar

/-!
# Two-sided cubic bounds for a single link in the operator chord
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm

theorem link_packing (k : ℕ) (a : 0 < k) {r : ℝ} (h : 2*r ≤ 1/(2*(k:ℝ))) :
    (k:ℝ)^3 * linkFraction r ≤ 1 := by
  obtain ⟨F,t⟩ := packed_centers k a
  have p : Pairwise (Function.onFun Disjoint (fun i => linkBall (F i) r)) := by
    intro i j z
    apply Set.disjoint_left.mpr
    intro u e b
    change ‖fundamental u - fundamental (F i)‖ < r at e
    change ‖fundamental u - fundamental (F j)‖ < r at b
    rw [norm_sub_rev] at e
    linarith only [t i j z,e,b,h,norm_sub_le_norm_sub_add_norm_sub
      (fundamental (F i)) (fundamental u) (fundamental (F j))]
  have v := measureReal_iUnion_fintype (μ:=gaugeHaar) p (fun _ => (linkBall_open _ _).measurableSet)
  have b := measureReal_mono (μ:=gaugeHaar) (Set.subset_univ (⋃ i, linkBall (F i) r))
  rw [measureReal_univ_eq_one,v] at b
  simp_rw [fun i => linkBall_equal (F i) 1 r] at b
  simpa [Fintype.card_fun,linkFraction] using b

theorem link_upper {r : ℝ} (p : 0 < r) : linkFraction r ≤ (8*r)^3 := by
  by_cases a : 1 ≤ 8*r
  · exact (link_unit r).trans (one_le_pow₀ a)
  let k := ⌊1/(4*r)⌋₊
  have x : 1/(4*r) < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have y := (div_lt_iff₀ (by positivity)).mp x
  have z : 1 < 8*r*k := by linarith only [y,not_le.mp a]
  have w : 0 < k := Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_right (zero_lt_one.trans z) (by positivity))
  have u : (k:ℝ) ≤ 1/(4*r) := Nat.floor_le (by positivity)
  have m := link_packing k w (r:=r)
    ((le_div_iff₀ (by positivity)).mpr (by linarith only [(le_div_iff₀ (by positivity)).mp u]))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^3)
  rw [←mul_pow,mul_comm (k:ℝ)]
  exact m.trans (one_le_pow₀ z.le)

theorem inverse_lower {M : ℕ} (m : 0 < M) :
    ((1/5832:ℝ)*(M:ℝ)⁻¹^3)*(n:ℝ)⁻¹^3 ≤ linkFraction ((M:ℝ)⁻¹/n) := by
  have h := single_ball (M*n) (Nat.mul_pos m (NeZero.pos n)) 1
  rw [linkFraction,div_eq_mul_inv (M:ℝ)⁻¹]
  rwa [Nat.cast_mul,mul_inv,mul_pow,←mul_assoc] at h

end ExactContacts.Marked
