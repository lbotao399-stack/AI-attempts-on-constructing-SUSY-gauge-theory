import XuGap.ActualMeasurementUniform
import XuGap.ActualShellAverage
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D}
  {P : ℝ→H→L[ℂ] H} {K : ℝ}
  (w : WardCore S g) (p : EnergyCut (S.P 0) P) (R : ℝ) (hk : 0≤K)

include w hk in
theorem actualMeasurement_uniform_fromMeans :
    ∃ C : ℝ,0≤C ∧ ∀ {E r : ℝ} (he : 0<E) (hr : 0<r), r*E≤1 →
      ∀ (A : Momentum→H→L[ℂ] H) (_h : RegularBand A) (_b : TransferBand (r*E) A),
        MeasurementOrbit g p he hr R K A →
        ∀ (f : ℕ→𝓢(Momentum,ℂ)),
        (∀ n, (∫ x,f n x)=(1:ℂ)) →
        (∀ n, (∫ x,‖f n x‖)=1) →
        Tendsto (fun n=>actualOrbitMean (f n) A) atTop (𝓝 0) →
        ‖A 0‖≤C*(r*E) := by
  obtain ⟨C,hC,hUniform⟩ := actualMeasurement_uniform_fromConstant w p R hk
  refine ⟨C,hC,?_⟩
  intro E r he hr hu A h b a f hMass hL1 hZero
  apply hUniform he hr hu A h b a
  intro j u v
  exact actualShell_excludes_ofMeans h b centerTest.test (shrinkingTransfer (r*E) j) f hMass hL1 hZero u v

#print axioms XuGap.actualMeasurement_uniform_fromMeans
end XuGap