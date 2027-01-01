import Su2Construction.Mixed

/-! Any slot may carry the equation. The sign of a left source and
the sign of the row permutation are independent. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Finset Equiv
attribute [local instance] slot_nonzero
variable (r : FixedRegulator) (m : ℝ) (q : ActualU1FiniteSourceRequest r)
  (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig)

theorem left_sign :
    (∫ U in S, c U * ((gaugeDensity r.beta U : ℂ) *
      leftSourceCoefficient U m q.degree (q.rows U) /
        denominator (n := r.geometry.n) r.beta m) ∂linkMeasure r.geometry.n) =
      (-1:ℂ)^(q.degree*(q.degree-1)/2) * measured r m q c S := by
  unfold measured
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  unfold leftSourceCoefficient coefficient
  ring

theorem word_permutation (U : r.gaugeConfig) (σ : Perm (Fin q.degree)) :
    fieldWord U m q.degree (q.rows U ∘ σ) =
      orientation σ * fieldWord U m q.degree (q.rows U) := by
  have h := permuted_word (orderedMatrix (majoranaMatrix U m)) (orderRows (q.rows U)) σ
  rw [Units.smul_def,zsmul_eq_mul] at h
  exact h

theorem measured_permutation (σ : Perm (Fin q.degree)) :
    measured r m (reorderSource r q σ) c S = orientation σ * measured r m q c S := by
  unfold measured
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  simp only [coefficient,reorderSource,word_permutation r m q U σ]
  ring

theorem measured_repeat (i j : Fin q.degree) (e : i ≠ j)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → q.rows U i = q.rows U j) :
    measured r m q c S = 0 := by
  have z (U : r.gaugeConfig) : coefficient r m q U = 0 := by
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [coefficient,ha]
    have t : fieldWord U m q.degree (q.rows U) = 0 :=
      repeated_word _ (orderRows (q.rows U)) i j (congrArg orderRow (h U ha)) e
    simp [coefficient,t]
  simp [measured,z]

theorem measured_degree (h : ¬ Even q.degree ∨ slotCount r.geometry.n < q.degree) :
    measured r m q c S = 0 := by
  have hz : slotCount r.geometry.n ≠ 0 := NeZero.ne _
  have he := slot_even r.geometry.n
  rw [Nat.even_iff] at he h
  have a : ¬ (q.degree ≤ slotCount r.geometry.n ∧
      (slotCount r.geometry.n - q.degree)%2 = 0) := by omega
  simp [measured,coefficient,fieldWord,orderedWord,hz,a]

variable {k : ℕ} (F : r.gaugeConfig → Fin (k+2) → r.slots → ℂ)
  (i : Fin (k+2)) (g : SourceRow r)

theorem recover_equation (he : ∀ U, F U i = equationRow r.spacing m U (g U)) :
    (⟨k+2,F⟩ : ActualU1FiniteSourceRequest r) =
    reorderSource r (withEquation r m (earlier r F i) (partner r F i) g) (slotMove i) := by
  have a (U : r.gaugeConfig) :
      (withEquation r m (earlier r F i) (partner r F i) g).rows U = F U ∘ slotMove i := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro l
      simp [withEquation,earlier,extendTest]
    · intro l
      fin_cases l
      · simp [withEquation,earlier,partner,extendTest]
      · simp [withEquation,earlier,extendTest,slotMove,he]
  unfold reorderSource
  congr 1
  funext U j
  simp only [a,Function.comp_apply,slotMove]
  exact (congrArg (F U) (swap_apply_self i (Fin.natAdd k (1:Fin 2)) j)).symm

theorem measured_slot (he : ∀ U, F U i = equationRow r.spacing m U (g U))
    (hF : InDomain r ⟨k+2,F⟩) (hc : Covered r c) (hg : Covered r g) :
    measured r m ⟨k+2,F⟩ c S =
      orientation (slotMove i) *
        (measured r m (earlier r F i) (paired r c (partner r F i) g) S -
          ∑ j, measured r m (replaceSource r (earlier r F i) (partner r F i) j)
            (paired r c (fun U => (earlier r F i).rows U j) g) S) := by
  rw [recover_equation r m F i g he,measured_permutation,
    measured_equation r m _ c S _ g (earlier_domain r F i hF) hc (partner_covered r F i hF) hg]

theorem separated_slot (he : ∀ U, F U i = equationRow r.spacing m U (g U))
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ j, j ≠ i → Apart r (g U) (F U j)) :
    measured r m ⟨k+2,F⟩ c S = 0 := by
  rw [recover_equation r m F i g he,measured_permutation]
  suffices measured r m (withEquation r m (earlier r F i) (partner r F i) g) c S = 0 by
    rw [this,mul_zero]
  apply measured_isolated
  intro U ha
  exact ⟨h U ha _ (partner_ne i),fun j => h U ha _ (earlier_ne i j)⟩

theorem physical_pair (hm : 0 ≤ m) (v w : r.slots → ℂ) :
    measured r m (withEquation r m (emptyRequest r)
      (fun _ => r.physicalFieldRow v) (fun _ => w)) (fun _ => 1) Set.univ =
        (r.spacing:ℂ)^4 * ((w ᵥ* (-charge)) ⬝ᵥ v) := by
  rw [measured_equation r m (emptyRequest r) _ _ _ _
    (fun i => Fin.elim0 i) (continuous_covered _ continuous_const)
    (continuous_covered _ continuous_const) (continuous_covered _ continuous_const)]
  have h : measured r m (emptyRequest r) (fun _ => 1) Set.univ = 1 :=
    (measured_original _ _ _).trans (partition_law _ _ hm).2.2.2
  have a (z : ℂ) : measured r m (emptyRequest r) (fun _ => z) Set.univ = z := by
    have e := congrArg (z * ·) h
    simpa only [measured,one_mul,mul_one,integral_const_mul] using e
  have e : paired r (fun _ => 1) (fun _ => r.physicalFieldRow v) (fun _ => w) =
      (fun _ => (r.spacing:ℂ)^4 * ((w ᵥ* (-charge)) ⬝ᵥ v)) := by
    funext U
    simp only [paired,one_mul,contact_volume]
  rw [e,a]
  simp [emptyRequest]

end XuGap.Su2Construction
end
