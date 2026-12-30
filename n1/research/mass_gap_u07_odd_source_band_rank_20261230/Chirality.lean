import PairObserver.Positive

/-! Chiral adjunction and the supported metric of the original fine half-overlap. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {β m u v : ℝ} {U : Config n}
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)

include ha

theorem adj_mass : star (massive U m) = chir * massive U m * chir := by
  rw [massive,star_add,star_smul,star_smul,star_one,actual_overlap_star β U ha]
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
    actual_chir_sq, Complex.star_def,Complex.conj_ofReal]

include hm in
theorem adj_center : (centered U m)ᴴ = chir * centered U m * chir := by
  have a := inverse_two_sided _ (massive_unit β U m ha hm)
  have e := inverse_chir_conjugate _ _ _ a.1 a.2 actual_chir_sq (adj_mass (m:=m) ha)
  change star (centered U m) = _
  conv_lhs => rw [centered,Matrix.star_mul,e,star_sub,star_one,actual_overlap_star β U ha]
  rw [← center_exchange β m U ha hm]
  have e' : 1-chir*overlap U*chir = chir*(1-overlap U)*chir := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,actual_chir_sq]
  rw [e']
  calc
    _ = chir * (massive U m)⁻¹ * (chir*chir) * (1-overlap U) * chir := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [actual_chir_sq,Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem metric :
    (1-overlap U) * (1-(overlap U)ᴴ) = 1-inverseEnergy U := by
  have h : overlap U * (overlap U)ᴴ = inverseEnergy U :=
    (actual_overlap_normal β U ha).symm
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h]
  have c := fine_circle ha
  rw [h] at c
  have a : (2:ℂ) • inverseEnergy U = inverseEnergy U + inverseEnergy U := two_smul _ _
  rw [a] at c
  calc
    _ = 1-(overlap U+(overlap U)ᴴ)+inverseEnergy U := by abel
    _ = _ := by rw [c]; abel

#print axioms ParityRank.adj_mass
#print axioms ParityRank.adj_center
#print axioms ParityRank.metric

end ParityRank
end
