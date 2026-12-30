import GroupedPaths.CompleteWord

/-! The full countable-path estimate applied to the actual three-list matrices. The hole and particle slots are distinct even at equal coarse sites. The order is the supplied exterior order. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948
variable {Ω f c : Type} {α : ℝ} [Fintype f] [DecidableEq f]

variable {Pplus J Pc Pminus P : Paths Ω α f f} {rp rm sj p : ℝ}
variable (h : ArgumentBounds Pplus J Pc Pminus P rp rm sj p)

variable {M Mc : Paths Ω α f f} {b : ℝ} (hm : M.both b) (hc : Mc.both b)

variable {Ep : Paths Ω α c f} {Eh : Paths Ω α f c} [Fintype c] [LinearOrder (SignedSlot c)]
    {e : ℝ} (he : 0 ≤ e) (hp : Ep.transpose.cap e) (hh : Eh.cap e) (hb : 0 ≤ b)
    (ha : 0 ≤ α) (x : Ω) (compP : Pc.read x = 1 - P.read x) (compM : Mc.read x = 1 - M.read x)
    {n : ℕ} (key : Fin n ↪ ActualSlots f)

def physicalOpen (Pplus J Pminus P : Matrix f f ℂ) (Ep : Matrix c f ℂ) (Eh : Matrix f c ℂ) :
    Matrix (ActualSlots f) (SignedSlot c) ℂ :=
  Matrix.fromCols ((Ep * actualCreation Pplus J P)ᵀ) (actualRemoval Pminus P * Eh)

def physicalPair (Pplus J Pminus P M : Matrix f f ℂ) :
    Matrix (ActualSlots f) (ActualSlots f) ℂ :=
  fun i j => continuedPair actualSide
    (orderedContract M (actualCreation Pplus J P) (actualRemoval Pminus P)) i j

omit [Fintype c] [LinearOrder (SignedSlot c)] in
theorem physical_pair_eq (Pplus J Pc Pminus P M Mc : Paths Ω α f f) (ha : 0 ≤ α) (x : Ω)
    (compP : Pc.read x = 1 - P.read x) (compM : Mc.read x = 1 - M.read x) :
    (pairPaths Pplus J Pc Pminus P M Mc).read x =
      physicalPair (Pplus.read x) (J.read x) (Pminus.read x) (P.read x) (M.read x) :=
  Matrix.ext (pair_read _ _ _ _ _ _ _ ha x compP compM)

include h hm hc he hp hh hb ha compP compM in
theorem physical_word {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (budget : max (rp*sj + rm) (max p 1) * e +
      (max (rp*sj + rm) (max p 1) * b * (max (rp*sj) rm + p + 1))/(r*w^2) ≤ r) :
    let op := physicalOpen (Pplus.read x) (J.read x) (Pminus.read x) (P.read x)
      (Ep.read x) (Eh.read x)
    let pr := physicalPair (Pplus.read x) (J.read x) (Pminus.read x) (P.read x) (M.read x)
    (∑ out : Finset (SignedSlot c), ‖wordRead op pr key w out‖) ≤ r^n ∧
    (∑ out : Finset (SignedSlot c), w^out.card * ‖wordUnscaled op pr key out‖) ≤ (w*r)^n := by
  have op : (openPaths Pplus J Pc Pminus P Ep Eh).read x =
      physicalOpen (Pplus.read x) (J.read x) (Pminus.read x) (P.read x) (Ep.read x) (Eh.read x) :=
    open_read _ _ _ _ _ _ _ ha x compP
  have pr := physical_pair_eq Pplus J Pc Pminus P M Mc ha x compP compM
  have o := h.open_cap he hp hh
  have z := (h.pair_both hm hc hb).1
  simpa only [op, pr] using
    And.intro (word_norm _ _ key ha x o z hr budget) (word_weighted _ _ key ha x o z hr budget hw)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.physicalOpen
#print axioms XuGap.GroupedPaths.physicalPair
#print axioms XuGap.GroupedPaths.physical_pair_eq
#print axioms XuGap.GroupedPaths.physical_word
