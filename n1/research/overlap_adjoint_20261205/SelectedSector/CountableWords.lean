import SelectedSector.HeatReach
import XuGap.OriginalU06SpectralWaveSeed851

/-! Countable physical words can be extracted even if only the
span of the original family is dense. Keep the actual labels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

theorem countable_dense_span [TopologicalSpace.SeparableSpace H] {Y : Type} [Nonempty Y]
    (a : Y → H) (h : Dense (↑(Submodule.span ℂ (range a)) : Set H)) :
    ∃ r : ℕ → Y, Dense (↑(Submodule.span ℂ (range (fun n => a (r n)))) : Set H) := by
  classical
  letI := (h.isSeparable_iff.mpr inferInstance).separableSpace
  obtain ⟨t,ht,hc,hd⟩ := h.exists_countable_dense_subset
  have h' (x : t) := Submodule.mem_span_finite_of_mem_span
    (show (x:H) ∈ Submodule.span ℂ (range a) from ht x.property)
  choose T hT hm using h'
  letI := hc.to_subtype
  let y := Classical.arbitrary Y
  let Z := insert (a y) (⋃ x : t, (T x : Set H))
  have hz : Z.Countable :=
    (countable_iUnion (fun x : t => (T x).countable_toSet)).insert _
  have he : Z ⊆ range a := insert_subset (mem_range_self y) (iUnion_subset hT)
  obtain ⟨e,he'⟩ := hz.exists_eq_range ⟨_,mem_insert _ _⟩
  choose r hr using fun n => he (show e n ∈ Z from he'.symm ▸ mem_range_self n)
  refine ⟨r,hd.mono ?_⟩
  intro x hx
  have hs : Z ⊆ range (fun n => a (r n)) := by
    rw [he']
    rintro _ ⟨n,rfl⟩
    exact ⟨n,hr n⟩
  exact Submodule.span_mono (show (T ⟨x,hx⟩:Set H) ⊆ range (fun n => a (r n)) from
    (subset_iUnion (fun u : t => (T u:Set H)) ⟨x,hx⟩).trans ((subset_insert _ _).trans hs))
      (hm ⟨x,hx⟩)

def boundedWord {Y : Type} (A : Y → H →L[ℂ] H) (u : H) (l : List Y) : H :=
  l.foldr (fun y v => A y v) u

def boundedSpan {Y : Type} (A : Y → H →L[ℂ] H) (u : H) : Submodule ℂ H :=
  Submodule.span ℂ (range (boundedWord A u))

theorem bounded_mem {Y : Type} (A : Y → H →L[ℂ] H) (u : H) (i : Y)
    {x : H} (hx : x ∈ (boundedSpan A u).topologicalClosure) :
    A i x ∈ (boundedSpan A u).topologicalClosure := by
  have h : MapsTo (A i) (boundedSpan A u : Set H) (boundedSpan A u : Set H) := by
    change boundedSpan A u ≤ (boundedSpan A u).comap (A i).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact Submodule.subset_span ⟨i::l,rfl⟩
  exact h.closure (A i).continuous hx

theorem separable_bounded {Y : Type} [Countable Y] (A : Y → H →L[ℂ] H) (u : H)
    (h : Dense (boundedSpan A u : Set H)) : TopologicalSpace.SeparableSpace H :=
  h.isSeparable_iff.mp ((countable_range (boundedWord A u)).isSeparable.span (R:=ℂ))

#print axioms XuGap.SelectedSector.countable_dense_span
#print axioms XuGap.SelectedSector.boundedWord
#print axioms XuGap.SelectedSector.boundedSpan
#print axioms XuGap.SelectedSector.bounded_mem
#print axioms XuGap.SelectedSector.separable_bounded
end XuGap.SelectedSector
