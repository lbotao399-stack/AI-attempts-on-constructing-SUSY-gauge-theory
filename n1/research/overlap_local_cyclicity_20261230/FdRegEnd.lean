import FdRegSmear
import FdRegBound
import FdGapFinite

/-!
# No regularity assumption on unrelated or singular bra words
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
variable {T : Theory} {I : Type} {n : ℕ} {a b : I} {K : I → I → ℂ} {E : I → T.H}
variable {g p q : (Fin n → E4) → ℂ} {X W : Set (Fin n → E4)}
variable {Z : ((Fin n → E4) × (Fin n → E4)) → ℂ} {u : (Fin n → Test) → I}

theorem regular_tests (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j) (d : RegularPair K b g u W Z) :
    ∃ (X : Set (Fin n → E4)) (H : I → (Fin n → E4) → ℂ),
      X ⊆ W ∧ OSInsertion.EuclideanTests K b g u X H Z := by
  have m : IsCompact (tsupport g) :=
    d.compact.of_isClosed_subset (isClosed_tsupport _) (d.inside.trans interior_subset)
  obtain ⟨X,k,o,l⟩ := exists_compact_between m isOpen_interior d.inside
  have e := l.trans interior_subset
  obtain ⟨Y,c,-,a⟩ := regular_points (T := T) E K b g u W Z r d X k l
  let H (i : I) (x : Fin n → E4) := ⟪E i,Y x⟫_ℂ
  have read (i j : I) (p : (Fin n → E4) → ℂ) (s : WordMode W u b g p j)
      (z : Function.support p ⊆ X) : K i j = ∫ x, p x * H i x := by
    obtain ⟨t,w⟩ := a j p s z
    rw [← r,w,← integral_inner t]
    simp only [H,inner_smul_right]
  refine ⟨X,H,e,k,d.weight,o,fun _ => continuousOn_const.inner c,
    d.pair.mono (Set.prod_mono e e),?_,?_,?_⟩
  · exact fun i => read i b g (Or.inl ⟨rfl,rfl⟩)
      ((subset_tsupport g).trans (o.trans interior_subset))
  · intro i f j
    exact (read i (u f) _ (box_mode (smaller_ordinary e j)) (smaller_weight j)).trans
      (box_mean _)
  intro f f' j j'
  rw [d.value _ _ _ _ (box_mode (smaller_ordinary e j)) (box_mode (smaller_ordinary e j')),
    box_means]

theorem regular_letters : RegularLettersClaim := by
  intro T L R E h U b r w
  obtain ⟨n,l,g,u,W,Z,e,p,d,j⟩ := w
  obtain ⟨X,H,t,q⟩ := regular_tests (T := T) r d
  exact finite_letters h U b l g u X H Z e p q fun f a => j f (smaller_ordinary t a)

#print axioms FieldReconstruction.regular_tests
#print axioms FieldReconstruction.regular_letters
end FieldReconstruction
