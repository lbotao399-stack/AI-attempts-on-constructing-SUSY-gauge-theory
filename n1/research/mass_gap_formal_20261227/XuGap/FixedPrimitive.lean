import XuGap.UnitReading
import XuGap.RootBand
import XuGap.HighDerivative

/-!
# The two shell estimates at separation one

The frame for an individual odd point field can differ from the frame
for the derivative. Only the even term needs both inner variations.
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
variable {χ : CompactTransfer} {s : ℝ} (A : CapLift X.action)

structure FixedPrimitive (X : ContinuumSector S L ι) (u : WeylPair)
    (D : ℝ → H →L[ℂ] H) where
  v : WeylPair
  frame : SpinFrame X u v
  r : ℝ
  reference : ℝ → H →L[ℂ] H
  original : CoherentSlice S physicalUnit D
  rotated : CoherentSlice S physicalUnit reference
  inner : InnerLimit X r v reference
  weight : frame.unitTurn 2 D reference

include A in
theorem FixedPrimitive.shell (a : FixedPrimitive X u D) (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate S.interior (X.fields.vacuum : H) s 3 (1/2) (X.shell.read χ.test D) := by
  obtain ⟨K,⟨k⟩⟩ := a.weight.even_family a.original a.rotated A a.inner
  have h := k.shell p s
  rw [show (2:ℝ)+1 = 3 by norm_num] at h
  exact h.congr (fun _ he _ δ _ _ => X.reference_read χ D he δ)

structure OddPrimitive (X : ContinuumSector S L ι) (D : ℝ → H →L[ℂ] H) where
  u : WeylPair
  v : WeylPair
  frame : SpinFrame X u v
  r : ℝ
  reference : ℝ → H →L[ℂ] H
  original : CoherentSlice S physicalUnit D
  rotated : CoherentSlice S physicalUnit reference
  localField : SliceApprox X physicalUnit r true reference
  j : ℝ
  high : 3/2 ≤ j
  weight : frame.unitTurn j D reference

include A in
theorem OddPrimitive.derivative (a : OddPrimitive X D) (p : TransferPatch χ (spinRay u) R) :
    ShellEstimate S.interior (X.fields.vacuum : H) s (7/2) (5/2)
      (X.shell.read χ.test (fun E => S.rayAct u E (D E))) := by
  obtain ⟨K,⟨k⟩⟩ := a.weight.odd_family a.original a.rotated A a.localField
  refine k.high p a.high (G := fun E x => X.shell.shift E x (S.rayAct u E (D E)))
    (fun E _ _ => X.shell.regular E _) (fun E he _ x => ?_) s
  rw [X.reference_orbit D he]
  simp only [JointSpectrum.rayAct]
  rw [X.shift_charge ((X.ray_family u).scale descentPhase) he false]
  exact X.shift_null he u (D E) x

#print axioms XuGap.FixedPrimitive.shell
#print axioms XuGap.OddPrimitive.derivative

end XuGap
