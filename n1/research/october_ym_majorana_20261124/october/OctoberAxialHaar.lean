-- SPDX-License-Identifier: Apache-2.0
import YM.Next.RANK.Axial

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Axial
open YM YM.Lattice YM.Wilson YM.Next.Rank.Axial MeasureTheory
open scoped BigOperators
variable {L : Side} {G : Gauge}

private theorem update_outside (U : Config G L) (p : Face (Per L))
    {e : Edge (Site L)} (off : e ∉ edges p) (u : G.El) :
    faceValue (Function.update U e u) p = faceValue U p := by
  obtain ⟨x,⟨i,j⟩,h⟩ := p
  rw [reads_four, not_or, not_or, not_or] at off
  rw [value_eq,value_eq]
  simp only [Function.update_of_ne (Ne.symm off.1),Function.update_of_ne (Ne.symm off.2.1),
    Function.update_of_ne (Ne.symm off.2.2.1),Function.update_of_ne (Ne.symm off.2.2.2)]

/-- Distinct tests of the charged faces factor even with an exterior insertion
    depending on all links outside the chosen swept set. -/
theorem charged_product (side : 1<L.val) (F : ↥(swept L) → G.El → ℝ)
    (continuousF : ∀ e, Continuous (F e)) (q : Config G L → ℝ) (continuousQ : Continuous q)
    (s : Finset (↥(swept L))) (outside : ∀ e ∈ s, ∀ U u, q (Function.update U e.val u)=q U) :
    (∫ U, (∏ e ∈ s,F e (faceValue U (charged e)))*q U ∂prior G L) =
    (∏ e ∈ s,∫ u,F e u ∂G.probHaar)*(∫ U,q U ∂prior G L) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases Finset.eq_empty_or_nonempty s with rfl|ne
  · simp
  obtain ⟨e,he,largest⟩ := Finset.exists_max_image s (fun i => priorityAt i.val) ne
  let rest (U : Config G L) := (∏ i ∈ s.erase e,F i (faceValue U (charged i)))*q U
  have cont : Continuous rest :=
    (continuous_finsetProd _ fun i _ => (continuousF i).comp (continuous_travel _ _)).mul continuousQ
  have fixed (U : Config G L) (v : G.El) : rest (Function.update U e.val v)=rest U := by
    unfold rest
    rw [outside e he U v]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    obtain ⟨other,mem⟩ := Finset.mem_erase.mp hi
    rw [update_outside U (charged i) (fun edge => (largest i mem).not_gt (pays_first e i edge other.symm))]
  have cancel := pull_link side (charged e) e.val (pays_here e) (F e) (continuousF e) rest cont fixed
  have tail := ih (s.erase e) (Finset.erase_ssubset he)
    (fun i mem => outside i (Finset.mem_of_mem_erase mem))
  simp only [rest] at cancel
  simp_rw [← Finset.mul_prod_erase s _ he,mul_assoc]
  rw [cancel,tail]

theorem charged_integral (h : 1<L.val) (F : G.El → ℝ) (hf : Continuous F) (s : Finset (↥(swept L))) :
    (∫ U : Config G L, (∏ i ∈ s,F (faceValue U (charged i))) ∂prior G L) =
    (∫ x,F x ∂G.probHaar)^s.card := by
  simpa using charged_product h (fun _ => F) (fun _ => hf) (fun _ => 1) continuous_const s
    (fun _ _ _ _ => rfl)

/-- Face-dependent Wilson weights, with a positive spectator independent of
    the swept links selected for integration. -/
theorem weighted_elimination (h : 1<L.val) (F : Face (Per L) → G.El → ℝ)
    (cont : ∀ p, Continuous (F p)) (weights : ∀ p u, F p u ∈ Set.Icc 0 1)
    (s : Finset (↥(swept L))) (q : Config G L → ℝ) (hq : Continuous q) (positive : ∀ U,0≤q U)
    (outside : ∀ e ∈ s, ∀ U u, q (Function.update U e.val u)=q U) :
    (∫ U, (∏ p : Face (Per L),F p (faceValue U p))*q U ∂prior G L) ≤
    (∏ e ∈ s,∫ u,F (charged e) u ∂G.probHaar)*(∫ U,q U ∂prior G L) := by
  classical
  haveI : IsFiniteMeasureOnCompacts (prior G L) := ⟨fun {_} _ => measure_lt_top _ _⟩
  rw [← charged_product h (fun e => F (charged e)) (fun e => cont _) q hq s outside]
  apply integral_mono
  · exact ((continuous_finsetProd _ fun i _ => (cont i).comp (continuous_travel _ _)).mul hq
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact ((continuous_finsetProd _ fun i _ => (cont (charged i)).comp (continuous_travel _ _)).mul hq
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro U
  apply mul_le_mul_of_nonneg_right _ (positive U)
  calc
    _ ≤ ∏ p ∈ s.image charged,F p (faceValue U p) :=
      Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
        (fun i _ => (weights i _).1) (fun i _ _ => (weights i _).2)
    _ = _ := Finset.prod_image (fun _ _ _ _ eq => charged_injective L eq)

theorem elimination (h : 1<L.val) (F : G.El → ℝ) (hf : Continuous F)
    (H : ∀ u,0≤F u) (K : ∀ u,F u≤1) :
    (∫ U : Config G L, (∏ p : Face (Per L),F (faceValue U p)) ∂prior G L) ≤
    (∫ u,F u ∂G.probHaar)^(3*Fintype.card (Site L)-3) := by
  simpa [swept_count] using weighted_elimination h (fun _ => F) (fun _ => hf)
    (fun _ u => ⟨H u,K u⟩) Finset.univ (fun _ => 1) continuous_const
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl)

end OctoberRecovery.Axial
#print axioms OctoberRecovery.Axial.charged_product
#print axioms OctoberRecovery.Axial.charged_integral
#print axioms OctoberRecovery.Axial.weighted_elimination
#print axioms OctoberRecovery.Axial.elimination
