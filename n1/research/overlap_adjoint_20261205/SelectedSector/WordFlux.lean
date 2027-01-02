import SelectedSector.WordJacobi
import XuGap.OriginalU11ActualOperators8Heat851

/-! Recover the actual original word flux and the lower-frame
generators from diagonal tests on first descendants. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] {S : JointSpectrum H}
variable {D : Variations S V} (h : Directions D)

variable (ht : TimeWard D)
include h ht

theorem Directions.pq (j : Fin 4) (i : Fin 2) (w : V) :
    D.read (D.p j (D.q i w)) = D.read (D.q i (D.p j w)) := by
  have he (k l : Fin 2) :
      D.read (originalRawMixedOp851 D.q D.bar k l (D.q i w)) =
      D.read (D.q i (originalRawMixedOp851 D.q D.bar k l w)) :=
    sub_eq_zero.mp (h.full_commute ht k l i w)
  fin_cases j <;> simp [Variations.p,pauliInverse,he]

theorem Directions.pb (j : Fin 4) (i : Fin 2) (w : V) :
    D.read (D.p j (D.bar i w)) = D.read (D.bar i (D.p j w)) :=
  Variations.conjugate_commutes (h.pAdj j) (h.pq ht j i) w

def Directions.flux (h : Directions D) (ht : TimeWard D) : OriginalU11RawFlux851 (V:=V) S :=
  originalU11RawFluxFromActual851 S D.read D.p D.q D.bar D.graph D.dense h.time h.pAdj
    D.adjoint D.mixed D.qq D.bb (h.pq ht) (h.pb ht)

theorem Directions.generator (j : Fin 4) :
    IsTranslationGenerator S j (((h.flux ht).physicalLower S).P j) :=
  originalU11RawPhysicalGeneratorsFromWords851 S (h.flux ht) j (h.strong j)

theorem Directions.fixed (w : V) (hw : S.cut 0 (D.read w) = D.read w)
    (i : Fin 2) (b : Bool) :
    originalRealCharge851 ((h.flux ht).physicalLower S) i b (D.read w) = 0 := by
  apply originalRealCharge_vacuum851
  apply norm_eq_zero.mp
  exact le_antisymm (((h.generator ht 0).cutoff.low 0 le_rfl (D.read w) hw).trans (by simp))
    (norm_nonneg _)

#print axioms XuGap.SelectedSector.Directions.pq
#print axioms XuGap.SelectedSector.Directions.pb
#print axioms XuGap.SelectedSector.Directions.flux
#print axioms XuGap.SelectedSector.Directions.generator
#print axioms XuGap.SelectedSector.Directions.fixed
end XuGap.SelectedSector
