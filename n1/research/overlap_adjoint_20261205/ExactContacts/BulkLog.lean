import ExactContacts.SiteLoss

/-!
# Uniform exponential moments of the total shortfall on A and P before normalization
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb

def localFamily (d m : ℕ) (β r : ℝ) (x : Site n) (F : Site n → Config n → ℂ) :=
  ∀ i, Continuous (F i) ∧ OnCurves d (F i) ∧ Supported (region x m) (F i) ∧
    Visible (Real.sqrt (β+1)) r (F i)

theorem exponential_loss (d m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) [NeZero n], 2*m+1 < n →
    ∀ β : ℝ, 1 ≤ β → β ≤ (n:ℝ)^2 → ∀ r : ℝ, 0 ≤ r →
    ∀ (x : Site n) (F : Site n → Config n → ℂ), localFamily d m β r x F →
    ∀ P : Bool, ∀ η : ℝ, 0 < η →
    (∫ U, Real.exp (fraction d m * losses F r η (periodic P U)) * bare P β U ∂linkMeasure n)
      ≤ scale n β * B^(n^4) := by
  obtain ⟨C,c,a⟩ := charged_trial d m (debit_pos (8*m))
  refine ⟨bulkPrice C,bulk_one c,?_⟩
  intro n _ v β p k r y x F l P η t
  obtain ⟨j,q⟩ := pow_unbounded_of_one_lt (max 1 (r/η)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨T,w,h⟩ := packing (enlarged x m)
  let G := fun z => charged d r η (debit (8*m)) (F z) (penalty β (origin x m) (8*m))
  have h' : n^4 ≤ T.card*((capacity m+capacity (8*m+1))^2+1) :=
    h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (enlarged_card x m) 2) _))
  have u := zero_le_one.trans p
  apply full_integral (J:=4^j) (G:=G) P w _ _ _ c u k
    (fun _ => (Real.exp_pos _).le) (losses_exp P x m d F r η p k h')
  · exact fun z => charged_cont _ _ _ t (l z).1 (penalty_cont _ _ _)
  · intro z
    apply charged_local
    · exact fun U V b => (l z).2.2.1 _ _ fun i e => b i (Finset.mem_union_left _ e)
    exact fun U V b => penalty_agree _ fun i e => b i (Finset.mem_union_right _ e)
  exact fun z => a n v β u r η y t j q.le x (F z) (l z).2.1 (l z).2.2.1 (l z).2.2.2

end ExactContacts.Fluctuation
