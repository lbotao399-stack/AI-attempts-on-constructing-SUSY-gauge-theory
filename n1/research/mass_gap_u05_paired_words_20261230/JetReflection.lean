import PairedWords.PeriodicMean
import PairedWords.ScalarMirror

/-! A plane certificate for the original, spatially varying scalar yields reflection positivity for its site average. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ} [NeZero n]

def JetInputs (D : Notes tr) (K : TableFamily tr) (i : ℕ) (μ : Fin 4) (R : ℝ) : Prop :=
  ∀ V ∈ D.G, ∀ᶠ N in atTop, ∃ m : ℕ, 0 < m ∧ (m : ℝ) * tr.a N ≤ R ∧
    (K i N).Period m V ∧ (K i N).Mirror μ V (D.θ μ V)

theorem JetInputs.cell {K : TableFamily tr} (h : JetInputs D K i μ R) :
    CellData (resetScalar D (sampleScalar K)) i μ (sampleScalar (averaged K)) R := by
  refine ⟨fun V _ => sample_regular _ _ _ V,fun V _ => sample_regular _ D _ V,?_⟩
  intro V hV
  filter_upwards [h V hV] with N hN
  obtain ⟨m,hm,hR,hp,hk⟩ := hN
  exact ⟨period_average D K hm hR hp,sample_star K D hk,sample_star (averaged K) D hk.average⟩

theorem jet_reflection {K : TableFamily tr}
    (h : Conventions (resetScalar D (sampleScalar (averaged K)))) (hr : 0 < R)
    (hk : ∀ᶠ i in atTop, ∀ μ, JetInputs D K i μ R)
    (hc : LargePeriods (resetScalar D (sampleScalar K))) :
    ReflectionPositiveO (resetScalar D (sampleScalar (averaged K))) := by
  apply averaged_reflection h hr
  filter_upwards [hk,hc] with i hi ci μ
  exact ⟨sampleScalar K,ci μ,(hi μ).cell⟩

#print axioms PairedWords.JetInputs
#print axioms PairedWords.JetInputs.cell
#print axioms PairedWords.jet_reflection

end PairedWords
end
