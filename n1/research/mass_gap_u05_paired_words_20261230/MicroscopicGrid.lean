import PairedWords.AdmitBasis

/-! A whole finite matrix of physical observations belongs to one and the same auxiliary experiment. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}
open scoped ComplexOrder
variable {I : Type} {P : I → Config n → Obs n} {β u : ℝ}

def pairedHeat (a : Fin 4) (b : Bool) (P : I → Config n → Obs n) (β u m : ℝ) :
    Matrix I I ℂ :=
  let F := bitFermions (occupation (n := n))
  fun x y => ∫ U : Config n, (gaugeDensity β U : ℂ) *
    prepared (readObs F b (linkStar a (P x (mirror a U)) * P y U)) (wilsonH U) u m ∂linkMeasure n

include h

theorem assemble_matrix (b : Bool) (hp : ∀ j, Physical a (P j))
    (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ∃ E : Experiment n a I, E.numerator = pairedHeat a b P β u m := by
  choose J ins O legal read using fun j => assemble h (hp j) b
  letI := ins
  let E : Experiment n a I := ⟨β,u,m,hb,hu,b,J,O,legal⟩
  refine ⟨E,?_⟩
  ext x y
  rw [high_entry h E]
  unfold highIntegral pairedHeat
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  let F := bitFermions (occupation (n := n))
  change (gaugeDensity β U : ℂ) * prepared (downWord h F b (O x) U * upWord h F b (O y) U)
    (wilsonH U) u m = _
  rw [(read x F U).2,(read y F U).1,← map_mul (readObs F b)]

theorem physical_gram [Fintype I] (b : Bool) (hp : ∀ j, Physical a (P j))
    (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    (pairedHeat a b P β u m).PosSemidef := by
  obtain ⟨E,he⟩ := assemble_matrix h b hp hb hu m
  rw [← he]
  exact E.psd h

#print axioms PairedWords.pairedHeat
#print axioms PairedWords.assemble_matrix
#print axioms PairedWords.physical_gram

end PairedWords
end
