import FdConeClaim
import ToVPMean
import ToVTTensor

/-!
# Extending the scalar profile to finite bra combinations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {n : ℕ} {E : I → T.H} {K : I → I → ℂ} {b : I} {D : Set I}
variable {g : (Fin n → E4) → ℂ} {X : Set (Fin n → E4)} {H : I → (Fin n → E4) → ℂ} {M : ℝ}

open OSInsertion

theorem cone_support (d : ConeData K D b g X H M) : Function.support g ⊆ X :=
  (subset_tsupport g).trans (d.inside.trans interior_subset)

theorem cone_integrable (d : ConeData K D b g X H M) : Integrable g :=
  (integrableOn_iff_integrable_of_support_subset (cone_support d)).mp
    (d.weight.continuousOn.integrableOn_compact d.compact)

theorem cone_weighted (d : ConeData K D b g X H M) (v : (Fin n → E4) → ℂ)
    (a : ContinuousOn v X) : Integrable (fun x => g x * v x) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := X) ?_).mp
    ((d.weight.continuousOn.mul a).integrableOn_compact d.compact)
  intro x hx
  exact cone_support d (show g x ≠ 0 from fun h => hx (by simp [h]))

theorem cone_span (d : ConeData K D b g X H M) (r : ∀ i j, ⟪E i,E j⟫_ℂ = K i j)
    {v : T.H} (h : v ∈ Submodule.span ℂ (Set.range E)) :
    ∃ p : (Fin n → E4) → ℂ, ContinuousOn p X ∧ ⟪v,E b⟫_ℂ = (∫ x, g x * p x) ∧
      ∀ u h, Ordinary X h → (∀ i, K i u = OSInsertion.average (tensor h) (H i)) →
        ⟪v,E u⟫_ℂ = OSInsertion.average (tensor h) p := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ⟨H i,d.entry i,(r i b).trans (d.original i),fun u _ _ e => (r i u).trans (e i)⟩
  | zero => exact ⟨0,continuousOn_const,by simp,fun _ _ _ _ => by simp [OSInsertion.average]⟩
  | add v w _ _ hv hw =>
    obtain ⟨p,c,a,t⟩ := hv
    obtain ⟨q,k,e,j⟩ := hw
    refine ⟨p+q,c.add k,?_,?_⟩
    · simp only [Pi.add_apply,mul_add,inner_add_left,a,e,
        integral_add (cone_weighted d p c) (cone_weighted d q k)]
    intro u h o b
    simp only [inner_add_left,t u h o b,j u h o b,OSInsertion.average,Pi.add_apply,smul_add,
      integral_add (integrable_avg d.compact (tensor_bump o) c)
        (integrable_avg d.compact (tensor_bump o) k)]
  | smul z v _ hv =>
    obtain ⟨p,c,a,t⟩ := hv
    refine ⟨fun x => conj z * p x,continuousOn_const.mul c,?_,?_⟩
    · simp only [inner_smul_left,a,mul_left_comm (g _ ) (conj z),integral_const_mul]
    intro u h o b
    rw [inner_smul_left,t u h o b]
    unfold OSInsertion.average
    simp only [← mul_smul_comm,integral_const_mul]

#print axioms FieldReconstruction.cone_support
#print axioms FieldReconstruction.cone_integrable
#print axioms FieldReconstruction.cone_weighted
#print axioms FieldReconstruction.cone_span
end FieldReconstruction
