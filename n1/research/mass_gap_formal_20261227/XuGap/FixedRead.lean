import XuGap.UnitSupport
import XuGap.SpinFrame

/-!
# Transfer families at the fixed reference separation

Only the two columns of the rotated field need the common polynomial
bound. The lab field keeps its own energy constants.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}
    {h : SliceGrowth D m C} {g : SliceGrowth B k K} {a : SliceGrowth A n L}
variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {Z : ContinuumSector J Λ ι}
variable {u v : WeylPair} {R j : ℝ} (T : SpinFrame Z u v)
    (P : CapLift Z.action)

def ShortSupport.reading (d : ShortSupport Z e r true D)
    (b : ShortSupport Z e R true B) (g : SliceGrowth B k K)
    (rot : ∀ E : GapScale, SliceTurn Z.action (T.boost E).g e (boostFactor E j) D B) :
    OddReading Z e j K R k D where
  form := J.finiteRead e D
  entry := CoherentSlice.entry d.1
  reference := J.finiteRead e B
  rotated := B
  read := CoherentSlice.entry b.1
  growth := g
  localized := b.localize g
  boost E he hu :=
    ⟨T.boost ⟨E,he,hu⟩,SliceTurn.boost (rot ⟨E,he,hu⟩)⟩

include P in
theorem SpinFrame.fixed (d : InnerSupport Z e r u D)
    (b : InnerSupport Z e R v B)
    (rot : ∀ E : GapScale, SliceTurn Z.action (T.boost E).g e (boostFactor E j) D B) :
    ∃ K, Nonempty (EvenShellFamily (fun c => J.interior (c*e)) (Z.fields.vacuum : H)
      j K (spinRay u) (sliceTranslate J e D)) := by
  obtain ⟨m₁,C₁,h₁,_⟩ := b.1.2
  obtain ⟨m₂,C₂,h₂,_⟩ := b.2.2
  have q := ShortSupport.reading T d.1 b.1
    (h₁.enlarge (le_max_left m₁ m₂) (le_max_left C₁ C₂))
    (fun E => (T.spin E).inner_left (rot E))
  have a := ShortSupport.reading T d.2 b.2
    (h₂.enlarge (le_max_right m₁ m₂) (le_max_right C₁ C₂))
    (fun E => (T.spin E).inner_right (rot E))
  exact ⟨_,Z.even_family P T.lab q a⟩

#print axioms XuGap.SpinFrame.fixed

end XuGap
