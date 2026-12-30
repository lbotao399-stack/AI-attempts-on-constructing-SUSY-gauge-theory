import TurClaim
import OsConeEnd

/-!
# The same cone words feed every imaginary rotation in the chosen plane
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric OsReflection VirtualRotation
namespace ConeRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {L : Type} {R : Alphabet L} {h : List L → ℂ} {c r : ℝ}
  {M : Motion R} {S : Space (Word R)}

theorem dense {P U} (s : Represents M S P U) (b : Turns R h c r) :
    letI := S.normed
    letI := S.inner
    Dense (Submodule.span ℂ (range (fun i => vectors b S i 0)) : Set S.H) := by
  letI := S.normed
  letI := S.inner
  refine (cone s c b.cone).1.mono (Submodule.span_mono ?_)
  rintro x ⟨w,e,rfl⟩
  refine ⟨⟨w,e⟩,?_⟩
  change S.read (b.turn 0 ⟨w,e⟩) = _
  rw [b.start]
  rfl

theorem continuous (k : Realizes (kernel R h) S) (b : Turns R h c r) (i : Index R c) :
    letI := S.normed
    ContinuousOn (vectors b S i) (Icc (-r) r) := by
  letI := S.normed
  letI := S.inner
  let X := Icc (-r) r
  have d (u v : X → ℝ) (hu : Continuous u) (hv : Continuous v)
      (x : ∀ y, |u y| ≤ r) (z : ∀ y, |v y| ≤ r) :
      Continuous (fun t => ⟪vectors b S i (u t),vectors b S i (v t)⟫_ℂ) := by
    simp only [vectors,k.1,b.balance i i _ _ (x _) (z _)]
    apply (b.diagonal i).comp_continuous (hu.add hv)
    intro t
    exact abs_le.mp ((abs_add_le _ _).trans (by linarith [x t,z t]))
  have m (y : X) : |y.val| ≤ r := abs_le.mpr y.property
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_vectors
  · exact d _ _ continuous_subtype_val continuous_subtype_val m m
  · intro y
    exact d _ (fun _ => y.val) continuous_subtype_val continuous_const m (fun _ => m y)

theorem curves {P U} (k : Realizes (kernel R h) S) (s : Represents M S P U)
    (b : Turns R h c r) :
    letI := S.normed
    letI := S.inner
    Curves r (vectors b S) := by
  letI := S.normed
  letI := S.inner
  refine ⟨b.radius,dense s b,continuous k b,?_⟩
  intro i j a ha u hu x hx y hy e
  rw [vectors,vectors,vectors,vectors,k.1,k.1,b.balance _ _ _ _ (abs_le.mpr ha) (abs_le.mpr hu),
    b.balance _ _ _ _ (abs_le.mpr hx) (abs_le.mpr hy),e]

#print axioms ConeRotation.dense
#print axioms ConeRotation.continuous
#print axioms ConeRotation.curves
end ConeRotation
