import GaClaim
import DmFactor

/-!
# The Gram identity descends through the word null space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem combination {x y : ι → H} (e : ∀ a b, ⟪y a,y b⟫_ℂ = ⟪x a,x b⟫_ℂ)
    (f g : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ y f,Finsupp.linearCombination ℂ y g⟫_ℂ =
    ⟪Finsupp.linearCombination ℂ x f,Finsupp.linearCombination ℂ x g⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f k a b => rw [map_add,map_add,inner_add_left,inner_add_left,a,b]
  | single i c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add f k a b => rw [map_add,map_add,inner_add_right,inner_add_right,a,b]
    | single j d => simp only [Finsupp.linearCombination_single,inner_smul_left,inner_smul_right,e]

theorem isometric_extension [CompleteSpace H] {x y : ι → H}
    (h : Dense ((Submodule.span ℂ (Set.range x)) : Set H))
    (e : ∀ a b, ⟪y a,y b⟫_ℂ = ⟪x a,x b⟫_ℂ) :
    ∃ A : H →ₗᵢ[ℂ] H, ∀ i, A (x i) = y i := by
  have d : DenseRange (Finsupp.linearCombination ℂ x) := by
    rw [← Finsupp.range_linearCombination] at h
    exact h
  have m (f : ι →₀ ℂ) :
      ‖Finsupp.linearCombination ℂ y f‖ = ‖Finsupp.linearCombination ℂ x f‖ := by
    have a := congrArg Complex.re (combination e f f)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact a
  obtain ⟨B,_,k⟩ := DominatedState.factor _ d (Finsupp.linearCombination ℂ y) zero_le_one
    (fun f => by rw [m,one_mul])
  have j (v : H) : ‖B v‖ = ‖v‖ :=
    d.induction_on (p := fun z => ‖B z‖ = ‖z‖) v
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => by simp only [k,m])
  refine ⟨{ B.toLinearMap with norm_map' := j },fun i => ?_⟩
  have a := k (Finsupp.single i 1)
  rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul] at a
  exact a

#print axioms SectorSymmetry.combination
#print axioms SectorSymmetry.isometric_extension
end SectorSymmetry
