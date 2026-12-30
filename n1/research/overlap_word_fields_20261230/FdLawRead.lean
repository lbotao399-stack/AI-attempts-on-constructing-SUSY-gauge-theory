import FdLawTests
import FdGramEnd
import GoT.Lib.Deriv

/-!
# Identify both orders of contraction against a single inserted column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}
variable {E : I → T.U.smooth} {K : Kernel T I} {F : OperatorField T}

theorem gram_total (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E))) :
    Dense (Submodule.span ℂ (Set.range fun i => (E i : T.H)) : Set T.H) := by
  have s : Submodule.span ℂ (Set.range E) ≤
      (Submodule.span ℂ (Set.range fun i => (E i : T.H))).comap T.U.smooth.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self i)
  refine Dense.mono ?_ d
  rintro _ ⟨u,h,rfl⟩
  exact s h

theorem kernel_star (r : Reads E K F) : StarData K ↔ WordStar (withField T F) E := by
  constructor
  · intro h V f g k p i j
    have e := h V f g k p i j
    rw [r,r,inner_conj_symm] at e
    exact e
  · intro h V f g k p i j
    rw [r,r,inner_conj_symm]
    exact h V f g k p i j

theorem gram_row (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (a : Adjoints (withField T F))
    (V : T.L) (f : Test) (j : I) (v : T.U.smooth) (z : ℂ) :
    Contract (Gram E) (fun k => ⟪(E k : T.H),(v : T.H)⟫_ℂ) (K V f j) z ↔
      z = ⟪(E j : T.H),(F V f v : T.H)⟫_ℂ := by
  let u := F (T.star V) (Deriv.cj f) (E j)
  have q (x : T.U.smooth) :
      ⟪(E j : T.H),(F V f x : T.H)⟫_ℂ = ⟪(u : T.H),(x : T.H)⟫_ℂ :=
    a V f _ (Deriv.cj_apply f) x (E j)
  have e : K V f j = fun k => ⟪(u : T.H),(E k : T.H)⟫_ℂ := funext fun k =>
    (r V f k j).trans (q (E k))
  rw [e,q]
  exact gram_contract _ (gram_total d) v u z

theorem gram_column (d : LocalCore.Total T.U (Submodule.span ℂ (Set.range E)))
    (r : Reads E K F) (V : T.L) (f : Test) (i j : I)
    (U : T.H ≃ₗᵢ[ℂ] T.H) (z : ℂ) :
    Contract (Gram E) (fun k => ⟪(E k : T.H),U.symm (E j)⟫_ℂ)
      (fun k => conj (K V f k i)) (conj z) ↔ z = ⟪(E j : T.H),U (F V f (E i))⟫_ℂ := by
  have e : (fun k => conj (K V f k i)) =
      fun k => ⟪(F V f (E i) : T.H),(E k : T.H)⟫_ℂ := by
    funext k
    rw [r,inner_conj_symm]
  rw [e]
  refine (gram_contract _ (gram_total d) (U.symm (E j)) (F V f (E i)) (conj z)).trans ?_
  rw [← U.inner_map_map (F V f (E i)) (U.symm (E j)),U.apply_symm_apply,← inner_conj_symm
    (U (F V f (E i))) (E j : T.H)]
  exact (starRingEnd ℂ).injective.eq_iff

#print axioms FieldReconstruction.gram_total
#print axioms FieldReconstruction.kernel_star
#print axioms FieldReconstruction.gram_row
#print axioms FieldReconstruction.gram_column
end FieldReconstruction
