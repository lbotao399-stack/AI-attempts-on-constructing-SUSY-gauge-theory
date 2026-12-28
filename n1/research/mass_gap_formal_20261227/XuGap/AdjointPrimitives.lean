import XuGap.AdjointTurn

/-!
# Both unit terms meet the physical shell hypotheses after taking adjoints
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
open ContinuousLinearMap
variable {A : LorentzAction S L} {g : L} {z : ℂ} {c : ℝ}

theorem SpinFrame.unitTurn.reverse {T : SpinFrame X u v}
    (h : T.unitTurn j D Y) : T.unitTurn j (adjointSlice D) (adjointSlice Y) :=
  fun E => SliceTurn.real_boost (h E)

def FixedPrimitive.reverse (a : FixedPrimitive X u D) :
    FixedPrimitive X u (adjointSlice D) where
  v := a.v
  frame := a.frame
  r := a.r
  reference := adjointSlice a.reference
  original := CoherentSlice.reverse a.original
  rotated := CoherentSlice.reverse a.rotated
  inner := a.inner.reverse
  weight := a.weight.reverse

def OddPrimitive.reverse (a : OddPrimitive X D) : OddPrimitive X (adjointSlice D) where
  u := a.u
  v := a.v
  frame := a.frame
  r := a.r
  reference := adjointSlice a.reference
  original := CoherentSlice.reverse a.original
  rotated := CoherentSlice.reverse a.rotated
  localField := a.localField.reverse
  j := a.j
  high := a.high
  weight := a.weight.reverse

def reverseOperator : (ℝ → H →L[ℂ] H) →ₛₗ[starRingEnd ℂ] (ℝ → H →L[ℂ] H) where
  toFun := adjointSlice
  map_add' := by intros; funext; simp only [adjointSlice,Pi.add_apply,map_add]
  map_smul' := by intros; funext; simp only [adjointSlice,Pi.smul_apply,map_smulₛₗ]

theorem oddPrimitives.reverse (h : D ∈ oddPrimitives X) :
    adjointSlice D ∈ oddPrimitives X := by
  change reverseOperator D ∈ oddPrimitives X
  unfold oddPrimitives at h
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a⟩ := hx
    exact Submodule.subset_span ⟨a.reverse⟩
  | zero => rw [map_zero]; exact (oddPrimitives X).zero_mem
  | add _ _ _ _ x y => rw [map_add]; exact (oddPrimitives X).add_mem x y
  | smul c _ _ x => rw [map_smulₛₗ]; exact (oddPrimitives X).smul_mem _ x

#print axioms XuGap.SpinFrame.unitTurn.reverse
#print axioms XuGap.oddPrimitives.reverse

end XuGap
