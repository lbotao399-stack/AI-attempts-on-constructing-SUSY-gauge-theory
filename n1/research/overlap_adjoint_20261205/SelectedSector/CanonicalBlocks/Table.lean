import PhysicalKeys.Reindex
import GroupedPaths.WordMatrices
import OriginalActualWickLetterWeight851

/-! Relabel the full finite output polynomial by a physical embedding. Keep the exact input and output letter weights. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851
open GroupedPaths
variable {Y S T : Type} [DecidableEq S] [DecidableEq T] [LinearOrder Y]

theorem pull_table (f : S → T) (O : T → List Y) (a : T → Y → ℂ) (c : T → T → ℂ)
    (l : List S) (y : Finset Y) :
    actualTableRead O a c (l.map f) y =
      actualTableRead (O ∘ f) (a ∘ f) (fun i j => c (f i) (f j)) l y := by
  rw [actualTableRead,actualTableRead,actualOccupiedOrderedWickOpen,actualOccupiedOrderedWickOpen,
    reindex_state]
  rfl

def embedding (p : List S) (hp : p.Nodup) : Fin p.length ↪ S :=
  ⟨p.get,fun _ _ h => hp.get_inj_iff.mp h⟩

variable [Fintype Y] (a : Matrix S Y ℂ) (c : Matrix S S ℂ)
    (p : List S) (hp : p.Nodup) (y : Finset Y)

theorem exact_word :
    wordUnscaled a c (embedding p hp) y =
      actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c p y := by
  have e := pull_table p.get (fun _ => (Finset.univ : Finset Y).toList)
    a c (List.finRange p.length) y
  rw [List.map_get_finRange] at e
  exact e.symm

theorem weighted_word {h : ℝ} (hh : 0 < h) :
    (h:ℂ)^p.length * wordRead a c (embedding p hp) h y =
      (h:ℂ)^y.card * actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c p y := by
  have e := actualTableLetterWeight (fun _ => (Finset.univ : Finset Y).toList)
    (fun i y => a (p.get i) y) (fun i j => c (p.get i) (p.get j)) (List.finRange p.length)
    y (h:ℂ) (Complex.ofReal_ne_zero.mpr hh.ne')
  rw [List.length_finRange] at e
  rw [← exact_word a c p hp y]
  exact e

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.pull_table
#print axioms XuGap.CanonicalBlocks.embedding
#print axioms XuGap.CanonicalBlocks.exact_word
#print axioms XuGap.CanonicalBlocks.weighted_word
