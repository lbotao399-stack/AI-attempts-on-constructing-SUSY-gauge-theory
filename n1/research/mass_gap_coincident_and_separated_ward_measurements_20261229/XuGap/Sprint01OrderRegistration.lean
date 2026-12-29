import XuGap.Sprint01Matching
import XuGap.Sprint01FixedInput

/-!
# Registration against U01 ordered fields and left sources

C D' is skew for derivatives along any admitted real link curve. The
two odd-block reversals below hold at every mass, even at a zero of
the Pfaffian. They do not reverse the internal order of the triple.
-/
noncomputable section
namespace XuGap.Sprint01
open Filter Topology
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ} [NeZero n]

theorem skewTangent (β : ℝ) (γ : ℝ → Config n) (B : Op n)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity β (γ t) ≠ 0)
    (hb : ∀ i j, HasDerivAt (fun t => overlap (γ t) i j) (B i j) 0) (i j : Slot n) :
    (charge (n := n) * B : Op n) i j = -(charge (n := n) * B : Op n) j i := by
  have hd (a b : Slot n) : HasDerivAt (fun t => majoranaMatrix (γ t) masslessTuning a b)
      ((charge (n := n) * B : Op n) a b) 0 := by
    simp only [majoranaMatrix, massive_zero, Matrix.mul_apply]
    exact HasDerivAt.sum (fun k _ => (hb k b).const_mul (charge a k))
  apply (hd i j).unique
  apply (hd j i).neg.congr_of_eventuallyEq
  filter_upwards [hg] with t ht
  have hs := skew_majorana β (γ t) masslessTuning ht (slotOrder n j) (slotOrder n i)
  simpa only [orderedMatrix, Equiv.symm_apply_apply] using hs

omit [NeZero n] in
theorem columnAnti (f g : Test (Slot n)) (V : Ket (Slot n)) :
    originalColumn n f (originalColumn n g V) = -originalColumn n g (originalColumn n f V) := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.neg_apply, column_apply]
  rw [raw_anti f g, map_neg]
  ring

theorem pairOrder (e : Even n) (U : Config n) (m : ℝ) (w i : Test (Slot n)) :
    fieldWord U m 2 ![w,i] = -fieldWord U m 2 ![i,w] := by
  have two {α : Type} (x y : α) : List.ofFn ![x,y] = [x,y] := rfl
  rw [← field_read, ← field_read, raw_ordered e, raw_ordered e, two, two,
    actWord_cons, actWord_cons, emptyWord, actWord_cons, actWord_cons, emptyWord,
    columnAnti w i, map_neg, mul_neg]

theorem tripleOrder (e : Even n) (U : Config n) (m : ℝ) (w i j k : Test (Slot n)) :
    fieldWord U m 4 ![w,i,j,k] = -fieldWord U m 4 ![i,j,k,w] := by
  rw [← field_read, ← field_read, raw_ordered e, raw_ordered e, fourList, fourList]
  simp only [actWord_cons, emptyWord]
  rw [columnAnti w i, columnAnti w j, columnAnti w k]
  simp only [map_neg, neg_neg, mul_neg]

theorem leftPair (e : Even n) (U : Config n) (w i : Slot n) :
    leftSourceCoefficient U masslessTuning 2 ![unitRow w,unitRow i] =
      (measured e).pair (original U) w i + (measured e).N w i * (measured e).L (original U) := by
  rw [leftSourceCoefficient, originalTwo e]
  norm_num

theorem leftFour (e : Even n) (U : Config n) (w i j k : Slot n) :
    let d := measured e
    let v := original U
    leftSourceCoefficient U masslessTuning 4 ![unitRow w,unitRow i,unitRow j,unitRow k] =
      d.four v w i j k + Readout.singles d.N (d.pair v) w i j k +
        Readout.pf4 d.N w i j k * d.L v := by
  rw [leftSourceCoefficient, originalFour e]
  norm_num

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.skewTangent
#print axioms XuGap.Sprint01.columnAnti
#print axioms XuGap.Sprint01.pairOrder
#print axioms XuGap.Sprint01.tripleOrder
#print axioms XuGap.Sprint01.leftPair
#print axioms XuGap.Sprint01.leftFour
