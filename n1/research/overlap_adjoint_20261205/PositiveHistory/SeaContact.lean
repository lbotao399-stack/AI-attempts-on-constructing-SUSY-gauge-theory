import SeaStage
import XuGap.IntegratedEquation
import XuGap.PhysicalOrder

/-! Equation incidents and the order of the original fields for the
actual read. We cancel no denominator on the zero-mass slice. -/

noncomputable section
open MeasureTheory Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1200000
attribute [local instance] slot_nonzero

variable (s : ActualU1ResidualStage) {k : ℕ}

theorem degree_zero (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ)
    (h : ¬ Even k ∨ slotCount s.reference.geometry.n < k) : s.read k f = 0 := by
  have hz : slotCount s.reference.geometry.n ≠ 0 := NeZero.ne _
  have he := slot_even s.reference.geometry.n
  rw [Nat.even_iff] at he h
  have a : ¬ (k ≤ slotCount s.reference.geometry.n ∧
      (slotCount s.reference.geometry.n - k)%2 = 0) := by omega
  simp [ActualU1ResidualStage.read, ActualU1ResidualStage.num, numerator,
    fieldWord,orderedWord,hz,a]

theorem stage_order (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ)
    (σ : Equiv.Perm (Fin k)) :
    s.read k (fun U => f U ∘ σ) = orientation σ * s.read k f := by
  have e (U : s.reference.gaugeConfig) :
      fieldWord U s.mass k (f U ∘ σ) = orientation σ * fieldWord U s.mass k (f U) := by
    have h := permuted_word (orderedMatrix (majoranaMatrix U s.mass)) (orderRows (f U)) σ
    rw [Units.smul_def,zsmul_eq_mul] at h
    exact h
  unfold ActualU1ResidualStage.read ActualU1ResidualStage.num numerator
  simp_rw [e,mul_left_comm (↑(gaugeDensity _ _):ℂ) (orientation σ),integral_const_mul]
  rw [mul_div_assoc]

theorem stage_repetition (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ)
    (i j : Fin k) (e : i ≠ j) (h : ∀ U, f U i = f U j) : s.read k f = 0 := by
  have t (U : s.reference.gaugeConfig) : fieldWord U s.mass k (f U) = 0 :=
    repeated_word _ (orderRows (f U)) i j (congrArg orderRow (h U)) e
  simp [ActualU1ResidualStage.read, ActualU1ResidualStage.num,numerator,t]

theorem stage_incident (U : s.reference.gaugeConfig)
    (f : Fin k → s.reference.slots → ℂ) (u g : s.reference.slots → ℂ) :
    (gaugeDensity s.reference.beta U:ℂ) * fieldWord U s.mass (k+2)
        (extendTest f (s.reference.physicalFieldRow u) (s.eqRow U g)) =
      gluinoPair s.reference u g * ((gaugeDensity s.reference.beta U:ℂ) *
        fieldWord U s.mass k f) -
      ∑ j, (eqDual s.reference g ⬝ᵥ f j) * ((gaugeDensity s.reference.beta U:ℂ) *
        fieldWord U s.mass k (Function.update f j (s.reference.physicalFieldRow u))) := by
  by_cases h : gaugeDensity s.reference.beta U = 0
  · simp [h]
  rw [ActualU1ResidualStage.eqRow,all_contacts _ _ h,contact_volume,gluinoPair,
    mul_sub,mul_left_comm,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

/-- Each bare contact carries the physical fourth power of the spacing.
The other k rows here need not themselves be bare gluino rows. -/
theorem stage_contacts (f : Fin k → s.reference.slots → ℂ) (u g : s.reference.slots → ℂ) :
    s.read (k+2) (fun U =>
      extendTest f (s.reference.physicalFieldRow u) (s.eqRow U g)) =
    gluinoPair s.reference u g * s.read k (fun _ => f) -
    ∑ j, (eqDual s.reference g ⬝ᵥ f j) *
      s.read k (fun _ => Function.update f j (s.reference.physicalFieldRow u)) := by
  let H := fun (z : Fin k → s.reference.slots → ℂ) (U : s.reference.gaugeConfig) =>
    (gaugeDensity s.reference.beta U:ℂ) * fieldWord U s.mass k z
  let V := fun j : Fin k => Function.update f j (s.reference.physicalFieldRow u)
  let T := fun j : Fin k => fun U : s.reference.gaugeConfig =>
    (eqDual s.reference g ⬝ᵥ f j) * H (V j) U
  have hi (z) : Integrable (H z) (linkMeasure s.reference.geometry.n) :=
    residual_source_integrable s k (fun _ => z) continuous_const
  have ht (j : Fin k) (_ : j ∈ univ) :
      Integrable (T j) (linkMeasure s.reference.geometry.n) := (hi _).const_mul _
  unfold ActualU1ResidualStage.read ActualU1ResidualStage.num numerator
  simp_rw [stage_incident]
  erw [integral_sub ((hi f).const_mul (gluinoPair s.reference u g))
    (integrable_finset_sum univ ht),integral_const_mul,integral_finset_sum univ ht]
  simp only [T,V,H,integral_const_mul,sub_div,Finset.sum_div,mul_div_assoc]

theorem stage_bare_contacts (f : Fin k → s.reference.slots → ℂ)
    (u g : s.reference.slots → ℂ) :
    s.read (k+2) (fun U => extendTest (s.reference.physicalFieldRow ∘ f)
      (s.reference.physicalFieldRow u) (s.eqRow U g)) =
    gluinoPair s.reference u g * s.read k (fun _ => s.reference.physicalFieldRow ∘ f) -
    ∑ j, gluinoPair s.reference (f j) g *
      s.read k (fun _ => s.reference.physicalFieldRow ∘ Function.update f j u) := by
  rw [stage_contacts]
  congr 1
  apply sum_congr rfl
  intro j _
  have h : Function.update (s.reference.physicalFieldRow ∘ f) j
      (s.reference.physicalFieldRow u) = s.reference.physicalFieldRow ∘ Function.update f j u := by
    funext i
    by_cases e : i = j
    · subst i; simp
    · simp [e]
  rw [h,Function.comp_apply,contact_volume]
  rfl

#print axioms XuGap.PositiveHistory.degree_zero
#print axioms XuGap.PositiveHistory.stage_order
#print axioms XuGap.PositiveHistory.stage_repetition
#print axioms XuGap.PositiveHistory.stage_incident
#print axioms XuGap.PositiveHistory.stage_contacts
#print axioms XuGap.PositiveHistory.stage_bare_contacts

end XuGap.PositiveHistory
