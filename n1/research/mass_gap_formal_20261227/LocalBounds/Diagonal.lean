import LocalBounds.StateMeasure
import LocalBounds.Cyclic
import LocalBounds.Copies
import LocalBounds.Gram

/-!
# Scalar diagonalization of any representation of C(X, ℂ)

For a compact Hausdorff X and an arbitrary complex Hilbert space, take
one copy of X for each cyclic vector. The multiplication identity is
proved by testing against continuous functions on one copy at a time.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

theorem Compose.copy_multiplier {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, (μ i).WeaklyRegular]
    (u v : Lp ℂ 2 (copies μ)) (f : C(X,ℂ))
    (h : ∀ i g, ⟪sheetVector μ i g,u⟫_ℂ = ⟪sheetVector μ i (star f * g),v⟫_ℂ) :
    ∀ᵐ z ∂copies μ, u z = f z.2 * v z := by
  let F (z : ι × X) := f z.2 * v z
  have mf : MemLp F 2 (copies μ) := by
    refine (Lp.memLp v).of_le_mul (c := ‖f‖)
      ((f.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul (Lp.memLp v).1) ?_
    filter_upwards with z
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
  let w := mf.toLp _
  have ew : w =ᵐ[copies μ] F := mf.coeFn_toLp
  have eq : u - w = 0 := by
    apply sheet_total
    intro i g
    rw [inner_sub_right,h,sub_eq_zero,
      sheet_pairing μ i (star f * g).continuous.measurable _ _ (sheet_value μ i _),
      sheet_pairing μ i g.continuous.measurable _ _ (sheet_value μ i _)]
    have hw : ∀ᵐ x ∂μ i, w (i,x) = F (i,x) := ae_of_ae_map measurable_prodMk_left.aemeasurable
      (ae_mono (Measure.le_sum (fun l => (μ l).map (Prod.mk l)) i) ew)
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx,ContinuousMap.mul_apply,ContinuousMap.star_apply,RCLike.inner_apply,RCLike.inner_apply,
      Complex.star_def,map_mul,starRingEnd_self_apply]
    change v (i,x) * (f x * conj (g x)) = f x * v (i,x) * conj (g x)
    ring
  rw [sub_eq_zero.mp eq]
  exact ew

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))

attribute [local instance] state_regular state_finite

theorem Compose.cyclic_representation {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (v : ι → H) (orth : ∀ i j, i ≠ j → cyclicOrth ρ (v i) (v j))
    (total : ∀ y : H, (∀ i f, ⟪ρ f (v i),y⟫_ℂ = 0) → y = 0) :
    ∃ W : H ≃ₗᵢ[ℂ] Lp ℂ 2 (copies (fun i => stateMeasure ρ (v i))),
      ∀ f y, ∀ᵐ z ∂copies (fun i => stateMeasure ρ (v i)), W (ρ f y) z = f z.2 * W y z := by
  let μ (i : ι) := stateMeasure ρ (v i)
  let a (j : ι × C(X,ℂ)) := ρ j.2 (v j.1)
  let b (j : ι × C(X,ℂ)) := sheetVector μ j.1 j.2
  have gram : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ := by
    rintro ⟨i,f⟩ ⟨j,g⟩
    change ⟪ρ f (v i),ρ g (v j)⟫_ℂ = ⟪sheetVector μ i f,sheetVector μ j g⟫_ℂ
    by_cases e : i = j
    · subst j
      rw [sheet_inner]
      exact state_inner ρ (v i) f g
    · rw [orth i j e f g,sheet_orthogonal μ e]
  obtain ⟨W,hW⟩ := gram_unitary a b gram (fun y h => total y fun i f => h (i,f))
    (fun y h => sheet_total μ y fun i f => h (i,f))
  have action (i : ι) (f : C(X,ℂ)) : W (ρ f (v i)) = sheetVector μ i f := hW (i,f)
  refine ⟨W,fun f y => copy_multiplier μ _ _ f ?_⟩
  intro i g
  rw [← action,← action,W.inner_map_map,W.inner_map_map,map_mul,map_star,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_left]

theorem Compose.diagonal_representation [MeasurableSpace H] [MeasurableSingletonClass H] :
    ∃ s : Set H, ∃ η : Measure (s × X), ∃ W : H ≃ₗᵢ[ℂ] Lp ℂ 2 η,
      ∀ f y, ∀ᵐ z ∂η, W (ρ f y) z = f z.2 * W y z := by
  obtain ⟨s,orth,total⟩ := cyclic_total ρ
  exact ⟨s,copies (fun i : s => stateMeasure ρ i.val),
    cyclic_representation ρ (fun i : s => i.val) orth total⟩

#print axioms XuGap.Compose.copy_multiplier
#print axioms XuGap.Compose.cyclic_representation
#print axioms XuGap.Compose.diagonal_representation
end XuGap
