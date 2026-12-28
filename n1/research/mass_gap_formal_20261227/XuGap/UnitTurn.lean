import XuGap.PointTurn
import XuGap.PhysicalUnits

/-!
# Covariance for one field at a fixed physical separation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem CoherentSlice.add (h : CoherentSlice S e D) (k : CoherentSlice S e Y) :
    CoherentSlice S e (D+Y) := by
  intro b c hb hc
  simp only [compressed,Pi.add_apply,mul_add,add_mul]
  exact congrArg₂ (· + ·) (h hb hc) (k hb hc)

def SpinFrame.unitTurn (T : SpinFrame X u v) (j : ℝ) (D Y : ℝ → H →L[ℂ] H) :=
  ∀ E : GapScale, SliceTurn X.action (T.boost E).g physicalUnit (boostFactor E j) D Y

variable {T : SpinFrame X u v} (h : T.unitTurn j D Y)

include h in
theorem SpinFrame.unitTurn.add (a : T.unitTurn j B W) : T.unitTurn j (D+B) (Y+W) := by
  intro E c d i k hc hd hi hk wi wk
  exact SliceTurn.add (h E) (a E) hc hd hi hk wi wk

include h in
theorem SpinFrame.unitTurn.scale (z : ℂ) : T.unitTurn j (z • D) (z • Y) := by
  intro E c d i k hc hd hi hk wi wk
  exact SliceTurn.scale (h E) z hc hd hi hk wi wk

include h in
theorem SpinFrame.unitTurn.left :
    T.unitTurn (j+1/2) (variationSlice (X.columnQ physicalUnit u) D)
      (variationSlice (X.columnQ physicalUnit v) Y) := by
  intro E c d i k hc hd hi hk wi wk
  exact (T.spin E).inner_left (h E) hc hd hi hk wi wk

include h in
theorem SpinFrame.unitTurn.right :
    T.unitTurn (j+1/2) (variationSlice (X.columnBar physicalUnit u) D)
      (variationSlice (X.columnBar physicalUnit v) Y) := by
  intro E c d i k hc hd hi hk wi wk
  exact (T.spin E).inner_right (h E) hc hd hi hk wi wk

theorem SpinFrame.unit_integral (T : SpinFrame X u v) (A B : WilsonWord (H →L[ℂ] H))
    (P : FinitePart) {m n : ℕ}
    (h : ∀ t, 0 ≤ t → T.unitTurn j (S.restore m (A.field t)) (S.restore n (B.field t))) :
    T.unitTurn j (S.restore m (A.integrated P)) (S.restore n (B.integrated P)) := by
  intro E c d i k hc hd hi hk wi wk
  exact A.turn B P (A := X.action) (g := (T.boost E).g) (z := boostFactor E j)
    (fun t ht => h t ht E) hc hd hi hk wi wk

#print axioms XuGap.CoherentSlice.add
#print axioms XuGap.SpinFrame.unitTurn.add
#print axioms XuGap.SpinFrame.unitTurn.scale
#print axioms XuGap.SpinFrame.unitTurn.left
#print axioms XuGap.SpinFrame.unitTurn.right
#print axioms XuGap.SpinFrame.unit_integral

end XuGap
