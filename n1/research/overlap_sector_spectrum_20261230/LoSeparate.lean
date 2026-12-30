import LoRawClaim

/-!
# Positive Euclidean time separates a word from a reflected word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {v w : W} {s : ℝ}

theorem separated (m : Motions P) (i : Positive P v) (j : Positive P w) :
    Disjoint (P.foot (P.mirror v)) (P.foot w) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨x,hx,rfl⟩ := m.mirror_foot _ hz
  have e := j _ h
  rw [Complex.neg_re,Complex.conj_re] at e
  linarith [i _ hx]

theorem symmetry (m : Motions P) (f : Functional P K) (i : Positive P v) (j : Positive P w)
    (a : Positive P (P.turn s v)) (b : Positive P (P.turn s w)) :
    ⟪P.val v,P.val (P.turn s w)⟫_ℂ = ⟪P.val (P.turn s v),P.val w⟫_ℂ := by
  have e := f.rotate _ _ (-s) (separated m i b)
  rw [m.turn_add,neg_add_cancel,m.turn_zero] at e
  rw [f.pair _ _ i b,f.pair _ _ a j,m.reflected,e]

#print axioms LorentzRaw.separated
#print axioms LorentzRaw.symmetry
end LorentzRaw
