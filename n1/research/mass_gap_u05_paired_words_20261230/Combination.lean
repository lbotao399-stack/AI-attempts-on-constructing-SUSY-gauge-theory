import PairedWords.Plane

/-! An arbitrary complex linear combination of half-polynomials. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

def combinePoly (P : ∀ i, Poly n a (J i)) (c : I → ℂ) : Poly n a (Σ i, J i) where
  coeff p U := c p.1 * (P p.1).coeff p.2 U
  words p := (P p.1).words p.2

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

theorem front_combine (P : ∀ i, Poly n a (J i)) (c : I → ℂ)
    (F : Fermions (Slot n) A) (U : Config n) :
    front (combinePoly P c) F U = ∑ i, c i • front (P i) F U := by
  rw [front,Fintype.sum_sigma]
  simp only [combinePoly,front,Finset.smul_sum,smul_smul]

variable [NeZero n]

theorem rear_combine (P : ∀ i, Poly n a (J i)) (c : I → ℂ)
    (F : Fermions (Slot n) A) (U : Config n) :
    rear (combinePoly P c) F U = ∑ i, conj (c i) • rear (P i) F U := by
  rw [rear,Fintype.sum_sigma]
  simp only [combinePoly,rear,Finset.smul_sum,smul_smul,map_mul,mul_assoc]

theorem combine_admit {P : ∀ i, Poly n a (J i)} (h : ∀ i, Admitted (P i)) (c : I → ℂ) :
    Admitted (combinePoly P c) := by
  constructor
  · intro p U V e
    exact congrArg (c p.1 * ·) ((h p.1).inside p.2 U V e)
  · intro p
    obtain ⟨hm,C,hC⟩ := (h p.1).bounded p.2
    refine ⟨measurable_const.mul hm,‖c p.1‖ * C,?_⟩
    intro U
    rw [combinePoly,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC U) (norm_nonneg _)
  · intro F hf g U
    rw [front_combine,front_combine]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).invariant F hf]

#print axioms PairedWords.combinePoly
#print axioms PairedWords.front_combine
#print axioms PairedWords.rear_combine
#print axioms PairedWords.combine_admit

end PairedWords
end
