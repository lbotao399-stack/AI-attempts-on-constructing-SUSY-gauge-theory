import PositiveMass.Margin
import Map.VacuumNonzero

/-! Real endpoints and the ordered one-point function at either mass. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
open XuGap XuGap.ActualU2GaugeMass

theorem nonzero_vac (tr : Trajectory) (i N : ℕ) : vac tr i N ≠ 0 := by
  unfold vac
  rcases (tr.m_nonneg i N).eq_or_lt with h|h
  · rw [← h]
    exact vacuum_reference tr i N
  · intro h₀
    have ht := actual_residual_denominator_positive (n := tr.size i N) (tr.β i N) (tr.m i N)
      (gauge_density_nonnegative _)
      (fun U hU => OriginalMeasure.vacuum_positive _ U (tr.lattice i N).even hU _ h)
      (identityConfig _) (identity_gauge_positive _)
    rw [h₀] at ht
    exact lt_irrefl _ ht

def carry (D : Notes tr) : Renormalization tr :=
  ⟨D.R.ren,D.R.ren_dim,D.R.ren_bound⟩

theorem raw_m (D : Notes tr) (i N : ℕ) (w : Word) :
    rawReading D i N (tr.m i N) w = wordVal (carry D) D.z i N w :=
  value_expect _ _ (raw_good (carry D) D.z i N w)

theorem raw_0 (D : Notes tr) (i N : ℕ) (w : Word) :
    rawReading D i N 0 w = wordVal D.R D.z i N w :=
  value_expect _ _ (raw_good D.R D.z i N w)

theorem ordered_m (D : Notes tr) (i N : ℕ) (w : Word) :
    orderedReading D i N (tr.m i N) w = wordO (carry D) D.z i N w := by
  rw [product_expect]
  exact value_expect _ _ (ordered_good (carry D) D.z i N w)

theorem ordered_0 (D : Notes tr) (i N : ℕ) (w : Word) :
    orderedReading D i N 0 w = wordO D.R D.z i N w := by
  rw [product_expect]
  exact value_expect _ _ (ordered_good D.R D.z i N w)

theorem order_single (R : Renormalization tr) (z : Subtraction) (i N : ℕ) (p : Mark) :
    wordO R z i N [p] = LatticeDag.Ordered.meanO R i N p.1 p.2 - z i N p.1 p.2 := by
  rw [product_expect, product, List.map_singleton, List.prod_singleton]
  have he : operator R z i N p =
      (fun U => LatticeDag.Ordered.order (R.smear i N p.1 p.2 U)) -
      z i N p.1 p.2 • (1 : Config (tr.size i N) → Obs (tr.size i N)) := by
    funext U
    simp [operator,Algebra.algebraMap_eq_smul_one]
  rw [he]
  exact expect_centred (nonzero_vac tr i N) (good_order (good_smear R i N p.1 p.2)) _

#print axioms PositiveMass.nonzero_vac
#print axioms PositiveMass.carry
#print axioms PositiveMass.raw_m
#print axioms PositiveMass.raw_0
#print axioms PositiveMass.ordered_m
#print axioms PositiveMass.ordered_0
#print axioms PositiveMass.order_single

end PositiveMass
end
