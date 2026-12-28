import XuGap.ProbeSpan

/-!
# One-point Euclidean spectators and their interpretation before an empty time interval

The single insertions may also be linear combinations of the listed
observations. Totality is required in the Hilbert space before damping.
It is enough to include ordinary compact-smear field words there.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)

variable {I : Type}

structure ExteriorStates (C : MultipletChart Z F) (I : Type) where
  eval : I → V →ₗ[ℂ] ℂ
  states : Set H
  total : Dense (Submodule.span ℂ states : Set H)
  buffered : ∀ x ∈ states, ∀ y ∈ states,
    C.formAt (J.buffered x) (J.buffered y) ∈ Submodule.span ℂ (range eval)

variable {C} (E : ExteriorStates C I)


theorem ExteriorStates.field_words (Z : ContinuumSector J Λ ι) :
    Dense (Submodule.span ℂ (range (fun l => (Z.fields.word l : H))) : Set H) := by
  apply (Z.fields.cyclic_hilbert Z.cyclic).mono
  change Z.fields.generated.map J.resolution.smooth.subtype ≤ _
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact Submodule.subset_span (Set.mem_range_self l)

theorem ExteriorStates.buffered_eq {s v : V} (h : ∀ i, E.eval i s = E.eval i v)
    (x : H) (hx : x ∈ E.states) (y : H) (hy : y ∈ E.states) :
    C.point s (J.buffered x) (J.buffered y) = C.point v (J.buffered x) (J.buffered y) := by
  have d := E.buffered x hx y hy
  change C.formAt (J.buffered x) (J.buffered y) s = C.formAt (J.buffered x) (J.buffered y) v
  generalize C.formAt (J.buffered x) (J.buffered y) = u at d ⊢
  induction d using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact h i
  | zero => rfl
  | add _ _ _ _ a b => rw [LinearMap.add_apply,LinearMap.add_apply,a,b]
  | smul _ _ _ a => rw [LinearMap.smul_apply,LinearMap.smul_apply,a]


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}

def ExteriorStates.separated (P : PointParity R) (k : C.realTests) (kt : C.allTests) :
    Separated I V where
  eval := E.eval
  detects h := C.point_ext P k kt (C.total_ext E.states E.total (E.buffered_eq h))

#print axioms XuGap.ExteriorStates.field_words
#print axioms XuGap.ExteriorStates.buffered_eq

end XuGap
