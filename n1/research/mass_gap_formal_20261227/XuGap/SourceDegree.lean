import XuGap.SourceIntegral
import XuGap.SourceTransport

/-!
# Insertions given as ordinary finite lists of rows

Pair consecutive sources in their listed order. The remaining degree
is fixed by the full top coefficient. If it is negative or odd, there
is no term of the exponential which can supply the missing slots.
-/

noncomputable section
open Matrix Equiv MeasureTheory
namespace XuGap

variable {k n : ℕ} [NeZero n]

def fitsDegree (n k : ℕ) : Prop := k % 2 = 0 ∧ k ≤ 12 * n ^ 4

instance (n k : ℕ) : Decidable (fitsDegree n k) := by
  unfold fitsDegree
  infer_instance

theorem fitsDegree_iff (n k : ℕ) [NeZero n] :
    fitsDegree n k ↔ ∃ r : ℕ, k + r * 2 = Fintype.card (FullSlot n) := by
  rw [fullSlot_count, fitsDegree]
  constructor
  · exact fun h => ⟨6 * n ^ 4 - k / 2, by omega⟩
  · rintro ⟨r,hr⟩
    omega

theorem degree_of_slots {P : Type*} [Fintype P]
    (e : (Fin k ⊕ Paired P) ≃ FullSlot n) : fitsDegree n k := by
  apply (fitsDegree_iff n k).mpr
  refine ⟨Fintype.card P, ?_⟩
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

omit [NeZero n] in
def consecutiveRows (h : fitsDegree n k) : Paired (Fin (k/2)) ≃ Fin k :=
  finProdFinEquiv.trans (finCongr (by have he := h.1; omega))

omit [NeZero n] in
theorem consecutiveRows_rank (h : fitsDegree n k) (a : Fin (k/2)) (i : Fin 2) :
    (consecutiveRows h (a,i)).val = i.val + 2 * a.val := rfl

def degreeSplit (h : fitsDegree n k) :
    (Fin (k/2) ⊕ Fin (6 * n ^ 4 - k/2)) ≃ MajoranaPairs n :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, MajoranaPairs, Fintype.card_prod, Fintype.card_fin,
      boxSite_count]
    have hl := h.2
    omega)

def rowCoefficient (A : CBlock (FullSlot n)) (B : Matrix (Fin k) (FullSlot n) ℂ) : ℂ :=
  if h : fitsDegree n k then
    orderedInsertion (degreeSplit h) A (B.submatrix (consecutiveRows h) id)
  else 0

theorem rowCoefficient_missing (A : CBlock (FullSlot n)) (B : Matrix (Fin k) (FullSlot n) ℂ)
    (h : ¬fitsDegree n k) : rowCoefficient A B = 0 := dif_neg h

theorem rowCoefficient_odd (A : CBlock (FullSlot n)) (B : Matrix (Fin k) (FullSlot n) ℂ)
    (h : k % 2 = 1) : rowCoefficient A B = 0 :=
  rowCoefficient_missing _ _ (fun h' => by have := h'.1; omega)

theorem rowCoefficient_excess (A : CBlock (FullSlot n)) (B : Matrix (Fin k) (FullSlot n) ℂ)
    (h : 12 * n ^ 4 < k) : rowCoefficient A B = 0 :=
  rowCoefficient_missing _ _ (fun h' => (not_le_of_gt h) h'.2)

theorem rowCoefficient_continuous {X : Type*} [TopologicalSpace X]
    {A : X → CBlock (FullSlot n)} {B : X → Matrix (Fin k) (FullSlot n) ℂ}
    (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => rowCoefficient (A x) (B x)) := by
  by_cases h : fitsDegree n k
  · simp only [rowCoefficient, dif_pos h]
    exact orderedInsertion_continuous _ ha (hb.matrix_submatrix _ _)
  · simp only [rowCoefficient, dif_neg h]
    exact continuous_const

end XuGap

#print axioms XuGap.fitsDegree_iff
#print axioms XuGap.degree_of_slots
#print axioms XuGap.consecutiveRows_rank
#print axioms XuGap.rowCoefficient_missing
#print axioms XuGap.rowCoefficient_odd
#print axioms XuGap.rowCoefficient_excess
#print axioms XuGap.rowCoefficient_continuous
