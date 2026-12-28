import XuGap.WilsonGap

/-!
# Damping an arbitrary local coefficient by an energy power

Split a local label into the two graded fields. Their ordinary
energy bounds give polynomial growth of the whole cut operator.
The coherent growth theorem then realizes it by a bounded kernel.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {c : ℝ} {m n : ℕ} {s v : V}

theorem MultipletChart.label_growth (v : V) : ∃ m K, SliceGrowth (C.full v) m K := by
  have a := (Z.pointApprox (C.label false v) physicalUnit zero_lt_one).poly
  have b := (Z.pointApprox (C.label true v) physicalUnit zero_lt_one).poly
  have e : C.full v =
      Z.pointSlice (C.label false v) physicalUnit + Z.pointSlice (C.label true v) physicalUnit := by
    funext c
    simp only [C.split,Pi.add_apply,ContinuumSector.pointSlice,physicalUnit,mul_one]
    rfl
  rw [e]
  exact ⟨_,_,a.add b⟩

theorem MultipletChart.local_kernel (v : V) :
    ∃ m K, ∀ c, 0 < c → J.restore m K c = C.full v c := by
  obtain ⟨m,K,k⟩ := C.label_growth v
  obtain ⟨A,_,e,_⟩ := k.realize (C.full_coherent v)
  exact ⟨_,A,e⟩

theorem MultipletChart.table_kernel (m : ℕ) (V₀ : Fin n → V) :
    ∃ d ≥ m, ∃ L : Fin n → H →L[ℂ] H,
      ∀ j c, 0 < c → J.restore d (L j) c = C.full (V₀ j) c := by
  choose k A h using fun j => C.local_kernel (V₀ j)
  let d := max m (Finset.univ.sup k)
  refine ⟨d,le_max_left _ _,fun j => J.lower (d-k j) (A j),?_⟩
  intro j c hc
  have hj : k j ≤ d := (Finset.le_sup (f := k) (Finset.mem_univ j)).trans (le_max_right _ _)
  rw [J.raise_to _ hj hc,h j c hc]

#print axioms XuGap.MultipletChart.label_growth
#print axioms XuGap.MultipletChart.local_kernel
#print axioms XuGap.MultipletChart.table_kernel

end XuGap
