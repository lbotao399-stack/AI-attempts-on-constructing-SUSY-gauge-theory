import XuGap.SlotChoices

/-!
# Quaternionic conjugation on whole ordered words
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*}

def TestWord.mapRow {H : Type*} (w : TestWord I) (q : (I → ℂ) → (H → ℂ)) :
    TestWord H := ⟨w.size,Matrix.of fun i => q (w.rows i)⟩

theorem TestWord.map_push {H : Type*} (w : TestWord I) (u : I → ℂ)
    (q : (I → ℂ) → (H → ℂ)) :
    (w.push u).mapRow q = (w.mapRow q).push (q u) := by
  simp only [TestWord.mapRow,TestWord.push,snocRow]
  congr 1
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · simp
    change q (Fin.snoc (α := fun _ => I → ℂ) w.rows u (Fin.last w.size)) j = _
    rw [Fin.snoc_last]
  intro a
  simp
  change q (Fin.snoc (α := fun _ => I → ℂ) w.rows u a.castSucc) j = _
  rw [Fin.snoc_castSucc]

theorem singleRows_map {H : Type*} (q : (I → ℂ) → (H → ℂ)) (l : List (I → ℂ)) :
    singleRows (l.map q) = (singleRows l).mapRow q := by
  induction l with
  | nil =>
    simp only [List.map_nil,singleRows,blankWord,TestWord.mapRow]
    congr 1
    ext i
    exact Fin.elim0 i
  | cons u l ih =>
    rw [List.map_cons,singleRows,singleRows,ih,TestWord.map_push]

variable [Fintype I] [DecidableEq I] {N : ℕ}

theorem singleValue_partner (o : I ≃ Fin N) (hn : 0 < N)
    {A J : CBlock I} (hj : barBlock J = J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ J A) (l : List (I → ℂ)) :
    singleValue o A (l.map (partner J)) = conj (singleValue o A l) := by
  rw [singleValue,singleValue,singleRows_map,slotWord_conj o hn hj ho hd ha]
  rfl

theorem mixed_norm (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    {A J : CBlock I} (hs : Aᵀ = -A) (hj : barBlock J = J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ J A) (l : List (I → ℂ)) :
    markSeries o markMixed (l.map (markWith (partner J))) (jointForm A A) =
      (Complex.normSq (singleValue o A l) : ℂ) := by
  rw [mixed_factor o hn hm _ A A hs hs,List.map_map,List.map_map]
  change singleValue o A (l.map id) * singleValue o A (l.map (partner J)) = _
  rw [List.map_id,singleValue_partner o hn hj ho hd ha,Complex.mul_conj]

end XuGap

#print axioms XuGap.TestWord.map_push
#print axioms XuGap.singleRows_map
#print axioms XuGap.singleValue_partner
#print axioms XuGap.mixed_norm
