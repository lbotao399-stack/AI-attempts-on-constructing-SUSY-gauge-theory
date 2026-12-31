import LinkVolume.SpectralTest

/-! A pointwise lower bound on the squared spectrum and the massless vacuum, with the physical number of pairs. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open BoundaryWords XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2VacuumSign

theorem sea_eigen (g : Geometry) {U : Config g.n} (h : gaugeDensity β U ≠ 0)
    (d : 0 ≤ δ) (r : 25214976*(g.n:ℝ)*δ ≤ 1) (e : near U δ) (i : Slot g.n) :
    ((64*(g.n:ℝ))⁻¹)^2 ≤ eigenSquare U i := by
  let a := (normalPos U).isHermitian
  let V := a.eigenvectorUnitary.val
  have u : star V*V = 1 := a.eigenvectorUnitary.property.1
  have z : star (overlap U)*overlap U = spec V (eigenSquare U) := a.spectral_theorem
  have t := sea_lower g h d r e (V*projector i)
  rw [squareSum_unitary u,projector_size,spectral_test u z] at t
  have gp : 0 < (g.n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) g.lower)
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
  exact t

theorem sea_vacuum (g : Geometry) {U : Config g.n} (h : gaugeDensity β U ≠ 0)
    (d : 0 ≤ δ) (r : 25214976*(g.n:ℝ)*δ ≤ 1) (e : near U δ) :
    (64*(g.n:ℝ))⁻¹ ^ (6*g.n^4) ≤ ‖vacuum U 0‖ := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (norm_nonneg _)
  rw [fourth g.even h le_rfl zero_le_one]
  have t := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => sq_nonneg ((64*(g.n:ℝ))⁻¹)) (fun i _ => sea_eigen g h d r e i)
  have a : Fintype.card (Slot g.n) = 12*g.n^4 :=
    (Fintype.card_congr (slotOrder g.n)).trans ((Fintype.card_fin _).trans (slotCount_eq _))
  simp only [Finset.prod_const,Finset.card_univ,a,← pow_mul] at t
  rw [← pow_mul,show 6*g.n^4*4 = 2*(12*g.n^4) by ring]
  simpa [massFactor] using t

#print axioms LinkVolume.sea_eigen
#print axioms LinkVolume.sea_vacuum

end LinkVolume
end
