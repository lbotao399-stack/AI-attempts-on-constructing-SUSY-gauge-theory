import SeaHopping.Singlet

/-! A single deterministic average over all forward links and spin coordinates suffices. Alternatively one can fix a link and a spin for the whole colour table before observing the field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

include hs in
theorem as_singlet (μ : Fin 4) (j : Slot s.reference.geometry.n) :
    response s (walkRow μ j) (readRow s j) = -(singlet s j.1 μ j.2.1).re := by
  rcases j with ⟨x,l,a⟩
  rw [response,link_identity hs,singlet_formula hs _ _ _ 0]

def uniform (s : ActualU1ResidualStage) :=
  (∑ t : Menu s.reference.geometry.n, singlet s t.2.1 t.1 t.2.2.1) /
    (Fintype.card (Menu s.reference.geometry.n) : ℂ)

include hs in
theorem uniform_floor : rate s.reference.geometry.n / 8 ≤ -(uniform s).re := by
  have h := mean_response hs
  simp_rw [as_singlet hs] at h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_neg_distrib] at h
  rw [uniform,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum,← neg_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact h

include hs in
theorem fix_link :
    ∃ (x : Site s.reference.geometry.n) (μ l : Fin 4),
      rate s.reference.geometry.n / 8 ≤ -(singlet s x μ l).re := by
  obtain ⟨μ,j,h⟩ := direction_exists hs
  rw [as_singlet hs] at h
  exact ⟨_,_,_,h⟩

include hs in
theorem matched_norm (x : Site s.reference.geometry.n) (μ l : Fin 4) (a : Fin 3) :
    ‖physical s (transport (.edge x μ) (otherSpin μ l) a) (readRow s (x,l,a))‖ =
      ‖singlet s x μ l‖ := by
  rw [singlet_formula hs x μ l a,norm_mul,coefficient_unit,one_mul]

#print axioms XuGap.SeaHopping.as_singlet
#print axioms XuGap.SeaHopping.uniform
#print axioms XuGap.SeaHopping.uniform_floor
#print axioms XuGap.SeaHopping.fix_link
#print axioms XuGap.SeaHopping.matched_norm

end XuGap.SeaHopping
