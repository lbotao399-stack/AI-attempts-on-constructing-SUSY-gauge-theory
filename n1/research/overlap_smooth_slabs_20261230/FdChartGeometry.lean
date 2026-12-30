import FdChartClaim

/-!
# A compact regular neighborhood built before any tensor is replaced
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {A : Chart T M P}
variable {n : ℕ} {p : Fin n → P} {f g : Fin n → Test} {h : List L → ℂ}
variable {W : Set (Fin n → E4)} {w b : Word R}

theorem open_config (n : ℕ) : IsOpen (offDiagonal n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have p : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i 0 := by
    apply eventually_all.mpr
    intro i
    have a : Continuous (fun y : Fin n → E4 => y i 0) := by fun_prop
    exact a.continuousAt (Ioi_mem_nhds (hx.1 i))
  have q : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → y i ≠ y j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact .of_forall fun _ e => (e h).elim
    have o : IsOpen {y : Fin n → E4 | y i ≠ y j} :=
      isOpen_ne_fun (continuous_apply i) (continuous_apply j)
    exact (eventually_mem_set.mpr (o.mem_nhds (hx.2.ne h))).mono fun _ e _ => e
  exact (p.and q).mono fun _ z => ⟨z.1,fun {i j} h => by_contra fun e => z.2 i j e h⟩

theorem tensor_support (f : Fin n → Test) :
    Function.support (complexTensor f) = Set.pi Set.univ (fun i => Function.support (f i)) := by
  ext x
  simp only [Function.mem_support,complexTensor,Finset.prod_ne_zero_iff,Finset.mem_univ,
    Set.mem_pi,Set.mem_univ,forall_true_left]

theorem product_support (f : Fin n → Test) :
    tsupport (complexTensor f) = Set.pi Set.univ (fun i => tsupport (f i)) := by
  unfold tsupport
  rw [tensor_support,closure_pi_set]

theorem tensor_continuous (f : Fin n → Test) : Continuous (complexTensor f) := by
  apply continuous_finset_prod
  intro i _
  exact (f i).continuous.comp (continuous_apply i)

theorem regular_region (a : Apart f) : ∃ W : Set (Fin n → E4), IsCompact W ∧
    tsupport (complexTensor f) ⊆ interior W ∧ W ⊆ offDiagonal n := by
  rw [product_support]
  refine exists_compact_between (isCompact_univ_pi fun i => (a.1 i).1)
    (open_config n) ?_
  intro x hx
  refine ⟨fun i => (a.1 i).2 _ (hx i (mem_univ _)),?_⟩
  intro i j z
  by_contra e
  exact Set.disjoint_left.mp (a.2 i j e) (hx i (mem_univ _))
    (z.symm ▸ hx j (mem_univ _))

#print axioms FieldReconstruction.open_config
#print axioms FieldReconstruction.tensor_support
#print axioms FieldReconstruction.product_support
#print axioms FieldReconstruction.tensor_continuous
#print axioms FieldReconstruction.regular_region
end FieldReconstruction
