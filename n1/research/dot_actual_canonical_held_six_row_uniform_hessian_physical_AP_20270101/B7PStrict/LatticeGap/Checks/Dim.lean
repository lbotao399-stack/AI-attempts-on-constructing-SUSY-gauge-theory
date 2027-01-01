import LatticeGap.Limit
import Mathlib.Data.Set.Finite.List

/-! Labels of bounded dimension form a finite-dimensional space. -/

noncomputable section
namespace LatticeGap

theorem Letter.three_le (x : Letter) : 3 ≤ x.weight := by
  cases x <;> simp only [Letter.weight] <;> omega

theorem letters_finite (n : ℕ) : {x : Letter | x.weight ≤ n}.Finite := by
  have hl := List.finite_length_le (Fin 4) n
  refine (((hl.prod (Set.finite_univ (α := Fin 4 × Fin 4))).image
    (fun p => Letter.curv p.1 p.2.1 p.2.2)).union
    ((hl.prod (Set.finite_univ (α := Fin 4))).image fun p => Letter.gluino p.1 p.2)).subset ?_
  rintro (⟨ds, ρ, σ⟩ | ⟨ds, α⟩) h
  · refine Or.inl ⟨(ds, ρ, σ), ⟨?_, trivial⟩, rfl⟩
    simp [Letter.weight] at h ⊢; omega
  · refine Or.inr ⟨(ds, α), ⟨?_, trivial⟩, rfl⟩
    simp [Letter.weight] at h ⊢; omega

theorem length_le_weight (l : List Factor) : l.length ≤ wordWeight l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have := p.1.three_le
    simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem weight_le_of_mem {l : List Factor} {p : Factor} (h : p ∈ l) :
    p.1.weight ≤ wordWeight l :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

theorem words_finite (n : ℕ) : {l : List Factor | wordWeight l ≤ n}.Finite := by
  have hF : {p : Factor | p.1.weight ≤ n}.Finite :=
    ((letters_finite n).prod (Set.finite_univ (α := Fin 3))).subset fun p hp => ⟨hp, trivial⟩
  haveI := hF.to_subtype
  refine ((List.finite_length_le {p : Factor | p.1.weight ≤ n} n).image
    (List.map Subtype.val)).subset ?_
  intro l hl
  refine ⟨l.attach.map fun p => ⟨p.1, (weight_le_of_mem p.2).trans hl⟩, ?_, ?_⟩
  · have hlen : (l.attach.map (fun p => (⟨p.1, (weight_le_of_mem p.2).trans hl⟩ : {p : Factor // p.1.weight ≤ n}))).length ≤ n := by
      rw [List.length_map, List.length_attach]
      exact (length_le_weight l).trans hl
    exact hlen
  · rw [List.map_map]
    exact List.attach_map_subtype_val l

instance rawDim_finite (n : ℕ) : FiniteDimensional ℂ (rawDim n) := by
  refine FiniteDimensional.span_of_finite ℂ (((words_finite n).image word).subset ?_)
  rintro P ⟨l, -, h, rfl⟩
  exact ⟨l, h, rfl⟩

theorem polyDim_le_rawDim (n : ℕ) : polyDim n ≤ rawDim n := fun _ h => h.1

instance polyDim_finite (n : ℕ) : FiniteDimensional ℂ (polyDim n) :=
  Submodule.finiteDimensional_of_le (polyDim_le_rawDim n)

instance labelsUpTo_finite (n : ℕ) : FiniteDimensional ℂ (labelsUpTo n) := by
  unfold labelsUpTo; infer_instance

instance labelDim_finite (n : ℕ) : FiniteDimensional ℂ (Label.dim n) :=
  Module.Finite.of_injective
    ((labels.subtype.comp (Label.dim n).subtype).codRestrict (labelsUpTo n) fun x => x.2)
    fun x y h => by
      have h1 : (x.1.1 : Classical) = y.1.1 := congrArg (fun z : labelsUpTo n => z.1) h
      exact Subtype.ext (Subtype.ext h1)

theorem rawDim_mono : Monotone rawDim := fun _ _ h =>
  Submodule.span_mono fun _ ⟨l, h0, h1, h2⟩ => ⟨l, h0, h1.trans h, h2⟩

theorem polyDim_mono : Monotone polyDim := fun _ _ h _ hP => ⟨rawDim_mono h hP.1, hP.2⟩

theorem labelsUpTo_mono : Monotone labelsUpTo := fun _ _ h => Submodule.map_mono (polyDim_mono h)

theorem labelDim_mono : Monotone Label.dim := fun _ _ h => Submodule.comap_mono (labelsUpTo_mono h)

theorem labelsUpTo_le (n : ℕ) : labelsUpTo n ≤ labels := le_iSup labelsUpTo n

/-- Every label has a dimension. -/
theorem label_exists_dim (V : Label) : ∃ n, V ∈ Label.dim n := by
  obtain ⟨n, h⟩ := (Submodule.mem_iSup_of_directed _ labelsUpTo_mono.directed_le).1 V.2
  exact ⟨n, h⟩

end LatticeGap
