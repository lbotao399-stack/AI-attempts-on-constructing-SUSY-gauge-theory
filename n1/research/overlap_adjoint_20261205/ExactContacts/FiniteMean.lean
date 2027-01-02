import ExactContacts.TrialGrid

/-!
# Exact independent finite averages and replacement of one sample
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def avg (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

theorem avg_const [Nonempty ι] (a : ℝ) : avg (fun _ : ι => a) = a := by
  have p : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ a p.ne'

theorem avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg,avg,avg,Finset.sum_add_distrib,add_div]

theorem avg_mono {f g : ι → ℝ} (r : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => r i) (Nat.cast_nonneg _)

theorem avg_nonneg {f : ι → ℝ} (r : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => r i) (Nat.cast_nonneg _)

variable [DecidableEq ι]

def exchange (l : ι) : ((ι → κ) × κ) ≃ ((ι → κ) × κ) where
  toFun x := (Function.update x.1 l x.2,x.1 l)
  invFun x := (Function.update x.1 l x.2,x.1 l)
  left_inv x := by simp
  right_inv x := by simp

theorem avg_replace [Nonempty κ] (f : (ι → κ) → ℝ) (l : ι) :
    avg (fun x : ι → κ => avg (fun i => f (Function.update x l i))) = avg f := by
  have p : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have e := Equiv.sum_comp (exchange (κ:=κ) l) (fun x => f x.1)
  simp only [exchange,Equiv.coe_fn_mk,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.mul_sum] at e
  simp only [avg,←Finset.sum_div,e,mul_div_cancel_left₀ _ p.ne']

theorem avg_prod (f : ι → κ → ℝ) :
    avg (fun x : ι → κ => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,Finset.prod_div_distrib,Fintype.prod_sum,Fintype.card_fun,
    Finset.prod_const,Finset.card_univ,Nat.cast_pow]

end ExactContacts.Fluctuation
