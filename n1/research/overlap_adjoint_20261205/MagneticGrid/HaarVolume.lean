import SphereCover
import XuGap.MagneticScales

/-!
# Quantitative Haar price in the original integration coordinates

The cells are used only to choose centers. All sets measured
below are open balls in the original compact group.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory Set
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Site Config fundamental gaugeHaar linkMeasure)

theorem cell_count (q : ℕ) : Fintype.card (Cells q) = 8*(2*q+1)^3 := by
  simp [Cells,Fintype.card_fun]
  ring

theorem cell_ball {q : ℕ} (hq : 0 < q) {u v : SU2} (h : cell q u = cell q v) :
    u ∈ linkBall v (4/q) := by
  change ‖fundamental u-fundamental v‖ < (4:ℝ)/q
  have e := cell_bound hq h
  have b : (0:ℝ) < (q:ℝ)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  nlinarith [sq_pos_of_pos b]

theorem haar_count (q : ℕ) (hq : 0 < q) (v : SU2) :
    1 ≤ (8:ℝ)*(2*q+1)^3 * gaugeHaar.real (linkBall v (4/q)) := by
  classical
  let center (i : Cells q) := if e : ∃ u, cell q u = i then e.choose else v
  have h (u : SU2) : cell q (center (cell q u)) = cell q u := by
    have e : ∃ x, cell q x = cell q u := ⟨u,rfl⟩
    rw [show center (cell q u) = e.choose from dif_pos e]
    exact e.choose_spec
  have cov : (⋃ i : Cells q, linkBall (center i) (4/q)) = univ := by
    apply eq_univ_of_forall
    intro u
    exact mem_iUnion.mpr ⟨cell q u,cell_ball hq (h u).symm⟩
  have t := measureReal_iUnion_fintype_le (μ := gaugeHaar)
    (fun i : Cells q => linkBall (center i) (4/q))
  rw [cov,measureReal_univ_eq_one] at t
  refine t.trans_eq ?_
  calc
    _ = ∑ _ : Cells q, gaugeHaar.real (linkBall v (4/q)) :=
      Finset.sum_congr rfl (fun i _ => linkBall_equal _ v _)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,cell_count,nsmul_eq_mul]
      push_cast
      rfl

theorem chord_haar (n : ℕ) (hn : 0 < n) (v : SU2) :
    (1/5832:ℝ)*(n:ℝ)⁻¹^12 ≤ gaugeHaar.real (linkBall v ((n:ℝ)⁻¹^4)) := by
  have step : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hn)
  have a := haar_count (4*n^4) (by positivity) v
  push_cast at a
  have e : (4:ℝ) / (4*(n:ℝ)^4) = (n:ℝ)⁻¹^4 := by rw [inv_pow]; field_simp
  rw [e] at a
  have c : (8:ℝ)*(2*(4*(n:ℝ)^4)+1)^3 ≤ 5832*(n:ℝ)^12 := by
    calc
      _ ≤ 8*(9*(n:ℝ)^4)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num)
      _ = _ := by ring
  have h := a.trans (mul_le_mul_of_nonneg_right c measureReal_nonneg)
  rw [inv_pow,←div_eq_mul_inv,div_div]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])

theorem haar_volume (S : MagneticScales) (V : Config S.n) (hc : S.c ≤ 1/5832) :
    S.volume ≤ (linkMeasure S.n).real (patch V ((S.n:ℝ)⁻¹^4)) := by
  have card : Fintype.card (Link S.n) = 4*S.n^4 := by
    simp [Link,Site]
    ring
  rw [patch_mass,MagneticScales.volume,←card,←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_le_prod
  · exact fun _ _ => mul_nonneg S.hc.le (by positivity)
  · intro i _
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (S.n:ℝ)⁻¹^12)).trans
      (chord_haar S.n S.hn (V i))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cell_count
#print axioms XuGap.MagneticGrid.cell_ball
#print axioms XuGap.MagneticGrid.haar_count
#print axioms XuGap.MagneticGrid.chord_haar
#print axioms XuGap.MagneticGrid.haar_volume
