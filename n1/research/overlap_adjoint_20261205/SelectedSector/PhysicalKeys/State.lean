import PhysicalKeys.Independent
import PhysicalKeys.Reindex

/-! The same labelled physical letter works in every subword. The signed exterior state gives precisely the retained coefficient with the prescribed letter weight. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualExteriorCoefficientRead851
  ActualWickLetterWeight851 ActualWickTablePolynomial851

abbrev letter := Σ i, label A C k i

def word (τ : assignment A C k key) : List (letter A C k) :=
  (List.finRange n).map (fun i => ⟨key i,τ i⟩)

theorem word_length (τ : assignment A C k key) : (word A C k key τ).length = n := by
  simp [word]

def contraction (h : ℝ) (x : Ω) (i j : letter A C k) :=
  pairRead A C k x i.1 j.1 i.2 j.2 / (h:ℂ)^2

variable [Fintype Y] [LinearOrder Y]

def opening (x : Ω) : letter A C k → (Y →₀ ℂ) :=
  actualOpenKernel (fun _ => (Finset.univ : Finset Y).toList)
    (fun i y => openRead A C k x i.1 y i.2) (fun _ y => y) (signedBasis Y)

def state (h : ℝ) (x : Ω) (w : List (letter A C k)) : ExteriorAlgebra ℂ (Y →₀ ℂ) :=
  recordsValue (opening A C k x) (contraction A C k h x) (actualWickRecords w)

theorem state_read {h : ℝ} (hh : 0 < h) (τ : assignment A C k key) (x : Ω) (y : Finset Y) :
    actualOutputCoefficient y (state A C k h x (word A C k key τ)) =
      reading A C k key h τ x y := by
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  have eq := actualTableLetterWeight (fun _ => (Finset.univ : Finset Y).toList)
    (outgoing A C k key τ x) (paired A C k key τ x) (List.finRange n) y (h:ℂ) hn
  rw [List.length_finRange] at eq
  rw [state,word,reindex_state,reading,table,← eq,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  rw [actualTableRead,actualOccupiedOrderedWickOpen]
  rfl

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.letter
#print axioms XuGap.PhysicalKeys.word
#print axioms XuGap.PhysicalKeys.word_length
#print axioms XuGap.PhysicalKeys.contraction
#print axioms XuGap.PhysicalKeys.opening
#print axioms XuGap.PhysicalKeys.state
#print axioms XuGap.PhysicalKeys.state_read
