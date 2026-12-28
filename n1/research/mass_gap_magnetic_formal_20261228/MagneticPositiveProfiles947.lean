import Mathlib

/-!
Positive off-diagonal test for the magnetic paired Gram kernel.
Exact Mathlib v4.19 API checked against pinned Mathlib source:
Topology/Closure.lean mem_closure_iff and
dense_compl_singleton_iff_not_open; Topology/Connected/Clopen.lean
IsClopen.eq_univ; Topology/Order/OrderClosed.lean isOpen_lt;
Topology/Instances/AddCircle.lean coe_eq_coe_iff_of_mem_Ico.
No regularity, UC, positivity of magnetic measure, or diagonal-null
measure theorem used. Trust-zero replay is documented in README.md.
-/

open Set MeasureTheory

namespace XuGap.MagneticPositiveProfiles947

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- A connected-in-the-preconnected-sense, T1, nontrivial space has no
isolated point. We record the precise dense-complement property needed. -/
theorem dense_complement_of_preconnected
    [T1Space X] [PreconnectedSpace X] [Nontrivial X] (x : X) :
    Dense ({x}ᶜ : Set X) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro hopen
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hopen⟩
  have hu : ({x} : Set X) = univ := hclopen.eq_univ (singleton_nonempty x)
  obtain ⟨y, hy⟩ := exists_ne x
  have hy' : y ∈ ({x} : Set X) := by rw [hu]; exact mem_univ y
  exact hy (by simpa using hy')

/-- Moving only the second argument suffices: a strict positive value of
a continuous section survives in a neighborhood; a dense complement to
the first point then gives a positive off-diagonal pair. -/
theorem positive_off_diagonal
    (K : X → X → ℝ)
    (hcont : ∀ x, Continuous (K x))
    (hdense : ∀ x : X, Dense ({x}ᶜ : Set X))
    (hpos : ∃ x y, 0 < K x y) :
    ∃ x y, x ≠ y ∧ 0 < K x y := by
  obtain ⟨x,y,hxy⟩ := hpos
  by_cases hne : x ≠ y
  · exact ⟨x,y,hne,hxy⟩
  · have he : x = y := not_ne_iff.mp hne
    subst y
    have ho : IsOpen {z : X | 0 < K x z} :=
      isOpen_lt continuous_const (hcont x)
    obtain ⟨z,hz,hzx⟩ :=
      (mem_closure_iff.mp (hdense x x)) _ ho hxy
    have hzx' : z ≠ x := by simpa using hzx
    exact ⟨x,z,Ne.symm hzx',hz⟩

end Topology

section Integral

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- The original paired Gram kernel satisfies K >= 0 and the normalized
double integral is 2. Only these inputs and continuous sections are
needed for existence of a strictly positive separated pair. No assumption
on measure of the diagonal is made. -/
theorem positive_off_diagonal_of_total
    (μ : Measure X) (K : X → X → ℝ)
    (hnonneg : ∀ x y, 0 ≤ K x y)
    (hcont : ∀ x, Continuous (K x))
    (hdense : ∀ x : X, Dense ({x}ᶜ : Set X))
    (htotal : (∫ x, (∫ y, K x y ∂μ) ∂μ) = 2) :
    ∃ x y, x ≠ y ∧ 0 < K x y := by
  apply positive_off_diagonal K hcont hdense
  by_contra! h
  have hz : ∀ x y, K x y = 0 := fun x y => le_antisymm (h x y) (hnonneg x y)
  simp only [hz, integral_zero] at htotal
  norm_num at htotal

end Integral

section Torus

abbrev UnitTorus4 := Fin 4 → UnitAddCircle

/-- The concrete unit magnetic torus is nontrivial. Exhibit the distinct
constant sections 0 and 1/2 in the quotient R/Z. -/
theorem unitTorus4_nontrivial : Nontrivial UnitTorus4 := by
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  have hhalf : (1/2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
  refine ⟨⟨fun _ => ((0 : ℝ) : UnitAddCircle),
    fun _ => ((1/2 : ℝ) : UnitAddCircle), ?_⟩⟩
  intro h
  have he : ((0 : ℝ) : UnitAddCircle) = ((1/2 : ℝ) : UnitAddCircle) :=
    congrFun h (0 : Fin 4)
  have hf := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hhalf).mp he
  norm_num at hf

theorem unitTorus4_dense_complement (x : UnitTorus4) :
    Dense ({x}ᶜ : Set UnitTorus4) := by
  letI : Nontrivial UnitTorus4 := unitTorus4_nontrivial
  exact dense_complement_of_preconnected x

end Torus

end XuGap.MagneticPositiveProfiles947

/- Explicit kernel dependency audit. -/
#print axioms XuGap.MagneticPositiveProfiles947.dense_complement_of_preconnected
#print axioms XuGap.MagneticPositiveProfiles947.positive_off_diagonal
#print axioms XuGap.MagneticPositiveProfiles947.positive_off_diagonal_of_total
#print axioms XuGap.MagneticPositiveProfiles947.unitTorus4_nontrivial
#print axioms XuGap.MagneticPositiveProfiles947.unitTorus4_dense_complement
