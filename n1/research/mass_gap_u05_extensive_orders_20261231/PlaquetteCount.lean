import LinkVolume.Collar

/-! Exactly six oriented plaquettes at each site in the donor product, including the smallest even torus. -/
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
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}

def faces (w : Site n → Fin 4 → Fin 4 → ℝ) :=
  ∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4, if μ<ν then w x μ ν else 1

omit [NeZero n] in
theorem faces_mono {w v : Site n → Fin 4 → Fin 4 → ℝ}
    (h : ∀ x μ ν, 0 ≤ w x μ ν) (a : ∀ x μ ν, w x μ ν ≤ v x μ ν) :
    faces w ≤ faces v := by
  have b (x : Site n) (μ ν : Fin 4) : 0 ≤ if μ<ν then w x μ ν else 1 := by
    split
    · exact h x μ ν
    exact zero_le_one
  apply Finset.prod_le_prod (fun x _ => Finset.prod_nonneg (fun μ _ =>
    Finset.prod_nonneg (fun ν _ => b x μ ν)))
  intro x _
  apply Finset.prod_le_prod (fun μ _ => Finset.prod_nonneg (fun ν _ => b x μ ν))
  intro μ _
  apply Finset.prod_le_prod (fun ν _ => b x μ ν)
  intro ν _
  split
  · exact a x μ ν
  exact le_rfl

omit [NeZero n] in
theorem faces_const (n : ℕ) (t : ℝ) :
    faces (n:=n) (fun _ _ _ => t) = t^(6*n^4) := by
  have f : (∏ μ : Fin 4, ∏ ν : Fin 4, if μ<ν then t else 1) = t^6 := by
    simp only [Fin.prod_univ_four]
    change 1*t*t*t * (1*1*t*t) * (1*1*1*t) * (1*1*1*1) = t^6
    ring
  have a : Fintype.card (Site n) = n^4 := by simp [Site]; ring
  simp only [faces,f,Finset.prod_const,Finset.card_univ,a,pow_mul]

#print axioms LinkVolume.faces
#print axioms LinkVolume.faces_mono
#print axioms LinkVolume.faces_const

end LinkVolume
end
