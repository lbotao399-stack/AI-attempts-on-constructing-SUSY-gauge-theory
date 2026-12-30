import PairedWords.CellValue
import PairedWords.MovingSample

/-! The site average is exactly the normalized translation average for each test with the chosen representatives in the chart. -/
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

def JetTable.Period (K : JetTable n) (m : ℕ) (V : Label) : Prop :=
  ∀ γ ∈ K.orders V, PeriodicCell m (fun x => K.entry V x γ)

def averaged (K : TableFamily tr) : TableFamily tr := fun i N => (K i N).average

theorem period_average (D : Notes tr) (K : TableFamily tr)
    (hm : 0 < m) (hR : (m : ℝ) * tr.a N ≤ R) (h : (K i N).Period m V) :
    CellAverage (resetScalar D (sampleScalar K)) (sampleScalar (averaged K)) i N V R := by
  haveI : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,hm,hR,?_⟩
  intro s f hf hg
  simp only [resetScalar,offsetVec]
  have he := fun j : Ranges m => translated_table (V := V) K (N := N) (steps s j) hf (hg j)
  simp only [he,mean_mul,mean_sum,mean_right_mul]
  rw [sampleScalar]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun γ hγ => ?_
  exact congrArg (fun c => c * profile γ f (tr.pos i N x)) ((h γ hγ).value s x).symm

#print axioms PairedWords.JetTable.Period
#print axioms PairedWords.averaged
#print axioms PairedWords.period_average

end PairedWords
end
