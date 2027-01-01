import ActualFineHDerivativeBudget
import ActualGroupedPowerBudget
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Real ambient derivative budgets of the exact fine raw slack and
its actual untruncated power. Noncommutative product bounds use the
ordered bilinear multiplication theorem. Degree 8k is an ambient
polynomial upper bound, not a claim that angle-chart derivatives
above that degree vanish. Uniform bounds are at embedded SU2 bases. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix YM.CF
open LocalHeat.Radial
open scoped BigOperators Matrix.Norms.L2Operator ContDiff
attribute [local instance] YM.CF.opCStarAlgebra

section Budget
variable {E A:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

def SixBound (f:E→A) (x:E) (C:ℝ) : Prop :=
  ∀ m:ℕ,m≤6→‖iteratedFDeriv ℝ m f x‖≤C

def VanishAbove (f:E→A) (d:ℕ) : Prop :=
  ∀ (x:E) (m:ℕ),d<m→iteratedFDeriv ℝ m f x=0

theorem six_const (c:A) (x:E) {C:ℝ} (h:‖c‖≤C) :
    SixBound (fun _ : E=>c) x C := by
  intro m _
  by_cases hm:m=0
  · subst m
    simpa only [norm_iteratedFDeriv_zero] using h
  · rw [iteratedFDeriv_const_of_ne hm,Pi.zero_apply,norm_zero]
    exact (norm_nonneg c).trans h

theorem six_mul {f g:E→A} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (x:E) {C D:ℝ} (hC:0≤C) (hD:0≤D)
    (bf:SixBound f x C) (bg:SixBound g x D) :
    SixBound (fun z=>f z*g z) x (64*C*D) := by
  intro m hm
  apply (norm_iteratedFDeriv_mul_le hf hg x (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).trans
  calc
    _≤∑ i∈Finset.range (m+1),(m.choose i:ℝ)*C*D := by
      apply Finset.sum_le_sum
      intro i hi
      have hi':i≤m := by have := Finset.mem_range.mp hi; omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i (hi'.trans hm)) (Nat.cast_nonneg _))
        (bg (m-i) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _=(2:ℝ)^m*C*D := by
      rw [←Finset.sum_mul,←Finset.sum_mul,show (∑ i∈Finset.range (m+1),(m.choose i:ℝ))=2^m by exact_mod_cast Nat.sum_range_choose m]
    _≤_ := by
      have hh : (2:ℝ)^m≤64 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hC) hD

theorem six_sub {f g:E→A} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (x:E) {C D:ℝ} (bf:SixBound f x C) (bg:SixBound g x D) :
    SixBound (fun z=>f z-g z) x (C+D) := by
  intro m hm
  rw [fun_iteratedFDeriv_sub_apply ((hf.of_le (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt)
    ((hg.of_le (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt)]
  exact (norm_sub_le ..).trans (add_le_add (bf m hm) (bg m hm))

theorem six_smul {f:E→A} (hf:ContDiff ℝ ∞ f) (x:E) (r:ℝ) {C:ℝ}
    (bf:SixBound f x C) : SixBound (fun z=>r•f z) x (|r| * C) := by
  intro m hm
  rw [iteratedFDeriv_const_smul_apply' ((hf.of_le (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt),
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (bf m hm) (abs_nonneg _)

theorem vanish_mul {f g:E→A} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    {d e:ℕ} (bf:VanishAbove f d) (bg:VanishAbove g e) : VanishAbove (fun z=>f z*g z) (d+e) := by
  intro x m hm
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply (norm_iteratedFDeriv_mul_le hf hg x (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).trans
  rw [Finset.sum_eq_zero]
  intro i hi
  have him:i≤m := by have := Finset.mem_range.mp hi; omega
  by_cases h : d < i
  · rw [bf x i h,norm_zero,mul_zero,zero_mul]
  · rw [bg x (m-i) (by omega),norm_zero,mul_zero]

theorem vanish_const (c:A) : VanishAbove (fun _ : E=>c) 0 := by
  intro x m hm
  rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hm),Pi.zero_apply]

end Budget

variable {N:ℕ+}

theorem rawFineH_contDiff (cut:Paper.Lattice N) : ContDiff ℝ ∞ (rawFineH cut) := by
  rw [rawFineH_quartic]
  exact contDiff_const.add (fineQuarticDiagonal_contDiff cut)

def fineHCost : ℝ := 13+24*quarticCost
theorem fineHCost_nonneg : 0≤fineHCost := by unfold fineHCost; positivity [quarticCost_nonneg]

theorem actual_fineH_sixBound (cut:Paper.Lattice N) (U:GaugeField (N*2)) :
    SixBound (rawFineH cut) (embedRaw U) fineHCost := by
  intro m hm
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=actual_SU2_H_six_ambient cut U
  have h0 : ‖iteratedFDeriv ℝ 0 (rawFineH cut) (embedRaw U)‖≤13 := by
    rw [norm_iteratedFDeriv_zero,rawFineH_exact]
    exact H_norm_unrestricted cut (fermionLinks U)
  interval_cases m
  · exact h0.trans (by unfold fineHCost; linarith [quarticCost_nonneg])
  · exact h1.trans (by unfold fineHCost; linarith [quarticCost_nonneg])
  · exact h2.trans (by unfold fineHCost; linarith [quarticCost_nonneg])
  · exact h3.trans (by unfold fineHCost; linarith [quarticCost_nonneg])
  · exact h4.trans (by unfold fineHCost; linarith [quarticCost_nonneg])
  · rw [h5,norm_zero]; exact fineHCost_nonneg
  · rw [h6,norm_zero]; exact fineHCost_nonneg

def rawFineSlack (cut:Paper.Lattice N) (U:RawFine N) : FieldOp N :=
  slack (rawFineH cut U)

theorem rawFineSlack_exact (cut:Paper.Lattice N) (U:GaugeField (N*2)) :
    rawFineSlack cut (embedRaw U)=slack (actualH cut (fermionLinks U)) := by
  unfold rawFineSlack
  rw [rawFineH_exact]

theorem rawFineSlack_contDiff (cut:Paper.Lattice N) : ContDiff ℝ ∞ (rawFineSlack cut) := by
  unfold rawFineSlack slack
  exact contDiff_const.sub (((rawFineH_contDiff cut).pow 2).const_smul (1/256:ℝ))

/-- A conservative uniform actual six-derivative cost. --/
def fineSlackCost : ℝ := 1+(1/256:ℝ)*(64*fineHCost*fineHCost)

theorem fineSlackCost_nonneg : 0≤fineSlackCost := by unfold fineSlackCost; positivity [fineHCost_nonneg]

theorem actual_fineSlack_sixBound (cut:Paper.Lattice N) (U:GaugeField (N*2)) :
    SixBound (rawFineSlack cut) (embedRaw U) fineSlackCost := by
  have hH:=rawFineH_contDiff cut
  have hb:=actual_fineH_sixBound cut U
  have hmul:=six_mul hH hH (embedRaw U) fineHCost_nonneg fineHCost_nonneg hb hb
  have hsmul:=six_smul (hH.mul hH) (embedRaw U) (1/256:ℝ) hmul
  unfold rawFineSlack slack fineSlackCost
  simpa only [pow_two,show |(1/256:ℝ)|=1/256 by norm_num] using
    six_sub (f:=fun _ : RawFine N=>(1:FieldOp N)) (g:=fun U=>(1/256:ℝ)•(rawFineH cut U*rawFineH cut U))
      contDiff_const ((hH.mul hH).const_smul _) (embedRaw U)
      (six_const (1:FieldOp N) _ (show ‖(1:FieldOp N)‖≤1 by simp)) hsmul

theorem rawFineSlack_vanishAbove_eight (cut:Paper.Lattice N) : VanishAbove (rawFineSlack cut) 8 := by
  have hH:=rawFineH_contDiff cut
  have hv:VanishAbove (rawFineH cut) 4 := fun x m hm=>rawFineH_derivative_zero_above_four cut hm x
  have h2:VanishAbove (fun U=>rawFineH cut U*rawFineH cut U) 8 := vanish_mul hH hH hv hv
  intro x m hm
  unfold rawFineSlack slack
  simp only [pow_two]
  rw [fun_iteratedFDeriv_sub_apply (contDiff_const.contDiffAt) (((hH.mul hH).const_smul (1/256:ℝ)).of_le
    (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt,
    iteratedFDeriv_const_of_ne (show m≠0 by omega),Pi.zero_apply,
    iteratedFDeriv_const_smul_apply' (((hH.mul hH).of_le (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffAt),
    h2 x m hm,smul_zero,sub_zero]

def rawFineSlackPower (cut:Paper.Lattice N) (k:ℕ) (U:RawFine N) : FieldOp N :=
  rawFineSlack cut U^k

def finePowerCost (k:ℕ) : ℝ := (64*fineSlackCost)^k

theorem finePowerCost_nonneg (k:ℕ) : 0≤finePowerCost k := by unfold finePowerCost; positivity [fineSlackCost_nonneg]

theorem rawFineSlackPower_contDiff (cut:Paper.Lattice N) (k:ℕ) :
    ContDiff ℝ ∞ (rawFineSlackPower cut k) := (rawFineSlack_contDiff cut).pow k

theorem actual_fineSlackPower_sixBound (cut:Paper.Lattice N) (U:GaugeField (N*2)) (k:ℕ) :
    SixBound (rawFineSlackPower cut k) (embedRaw U) (finePowerCost k) := by
  induction k with
  | zero =>
    have he : rawFineSlackPower cut 0=(fun _ : RawFine N=>(1:FieldOp N)) := by funext U; simp [rawFineSlackPower]
    rw [he]
    simpa [finePowerCost] using six_const (1:FieldOp N) (embedRaw U) (show ‖(1:FieldOp N)‖≤1 by simp)
  | succ k ih =>
    have he : rawFineSlackPower cut (k+1)=(fun U=>rawFineSlackPower cut k U*rawFineSlack cut U) := by funext U; simp [rawFineSlackPower,pow_succ]
    rw [he]
    have h:=six_mul (rawFineSlackPower_contDiff cut k) (rawFineSlack_contDiff cut) (embedRaw U)
      (finePowerCost_nonneg k) fineSlackCost_nonneg ih (actual_fineSlack_sixBound cut U)
    unfold finePowerCost at *
    rw [pow_succ]
    have he' : (64*fineSlackCost)^k*(64*fineSlackCost)=64*(64*fineSlackCost)^k*fineSlackCost := by ring
    rw [he']
    exact h

theorem rawFineSlackPower_vanishAbove (cut:Paper.Lattice N) (k:ℕ) :
    VanishAbove (rawFineSlackPower cut k) (8*k) := by
  induction k with
  | zero =>
    have he : rawFineSlackPower cut 0=(fun _ : RawFine N=>(1:FieldOp N)) := by funext U; simp [rawFineSlackPower]
    rw [he,Nat.mul_zero]
    exact vanish_const _
  | succ k ih =>
    have he : rawFineSlackPower cut (k+1)=(fun U=>rawFineSlackPower cut k U*rawFineSlack cut U) := by funext U; simp [rawFineSlackPower,pow_succ]
    rw [he,Nat.mul_succ]
    exact vanish_mul (rawFineSlackPower_contDiff cut k) (rawFineSlack_contDiff cut)
      ih (rawFineSlack_vanishAbove_eight cut)

#print axioms six_mul
#print axioms vanish_mul
#print axioms actual_fineH_sixBound
#print axioms actual_fineSlack_sixBound
#print axioms rawFineSlack_vanishAbove_eight
#print axioms actual_fineSlackPower_sixBound
#print axioms rawFineSlackPower_vanishAbove
end Step18Aux.LocalHeat.Derivative
