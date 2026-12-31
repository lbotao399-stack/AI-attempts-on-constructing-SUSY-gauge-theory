import ChargeLimit.FullRead
import ChargeLimit.Uniform

/-! Two uses of uniform boundedness, on expanding balls and then on
approach to the boundary. No common pointwise bound at the boundary
is part of the assumption. -/
noncomputable section
open Paper MeasureTheory Metric Filter SchwartzKernel
open scoped Topology
namespace ChargeLimit.Ordered

def IsForm (F : Test → ℂ) : Prop := ∃ L : Test →L[ℂ] ℂ, ⇑L = F

namespace IsForm
variable {F : Test → ℂ}

lemma continuous (h : IsForm F) : Continuous F := by
  obtain ⟨L,rfl⟩ := h
  exact L.continuous

lemma linear (h : IsForm F) (z : ℂ) (f g : Test) :
    F (z • f + g) = z * F f + F g := by
  obtain ⟨L,rfl⟩ := h
  rw [map_add,map_smul,smul_eq_mul]

lemma sum {ι : Type*} [Fintype ι] {G : ι → Test → ℂ} (h : ∀ i, IsForm (G i)) (a : ι → ℂ) :
    IsForm fun f => ∑ i, a i * G i f := by
  choose L he using h
  refine ⟨∑ i, a i • L i,?_⟩
  funext f
  simp only [sum_apply,smul_apply,smul_eq_mul,he]

lemma limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot] {G : α → Test → ℂ}
    (hg : ∀ i, IsForm (G i)) (ht : ∀ f, Tendsto (fun i => G i f) l (𝓝 (F f))) : IsForm F := by
  letI : BaireSpace Test := test_baire
  choose L hL using hg
  have hl : Tendsto (fun i f => L i f) l (𝓝 F) := by
    rw [tendsto_pi_nhds]
    intro f
    simpa only [hL] using ht f
  exact ⟨continuousLinearMapOfTendsto L hl,rfl⟩

variable {k : ℕ} {A : Points k → ℂ}

lemma integral_on (i : Fin k) (hA : Continuous A) {K : Set (Points k)} (hK : IsCompact K) :
    IsForm fun f => ∫ x in K, f (x i) * A x := by
  have hi (f : Test) : IntegrableOn (fun x : Points k => f (x i) * A x) K :=
    ((f.continuous.comp (continuous_apply i)).mul hA).continuousOn.integrableOn_compact hK
  let L : Test →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x in K, f (x i) * A x
    map_add' := fun f g => by
      simp only [add_apply,add_mul,integral_add (hi f) (hi g)]
    map_smul' := fun z f => by
      simp only [smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
      rfl
  }
  have hL (f : Test) : ‖L f‖ ≤ sn 0 f * ∫ x in K, ‖A x‖ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((hA.norm.continuousOn.integrableOn_compact hK).const_mul _) (Eventually.of_forall fun x =>
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (norm_le_sn 0 f (x i)) (norm_nonneg _)))
  have hc : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have hm : Continuous fun g : Test => sn 0 (g-f) * ∫ x in K, ‖A x‖ :=
      ((continuous_sn 0).comp (continuous_id.sub continuous_const)).mul continuous_const
    have he := hm.tendsto f
    rw [sub_self,map_zero,zero_mul] at he
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) he
    rw [← map_sub]
    exact hL _
  exact ⟨⟨L,hc⟩,rfl⟩

theorem integral (i : Fin k) (hA : Continuous A)
    (hi : ∀ f : Test, Integrable fun x : Points k => f (x i) * A x) :
    IsForm fun f => ∫ x, f (x i) * A x := by
  let K := fun n : ℕ => closedBall (0:Points k) (n:ℝ)
  refine limit (l:=atTop) (fun n => integral_on i hA (isCompact_closedBall _ (n:ℝ))
    (K:=K n)) ?_
  intro f
  have he := tendsto_setIntegral_of_monotone (s:=K) (fun _ => measurableSet_closedBall)
    (fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.mpr h)) (hi f).integrableOn
  rw [show (⋃ n, K n) = Set.univ from iUnion_closedBall_nat _,setIntegral_univ] at he
  exact he

end IsForm
end ChargeLimit.Ordered
