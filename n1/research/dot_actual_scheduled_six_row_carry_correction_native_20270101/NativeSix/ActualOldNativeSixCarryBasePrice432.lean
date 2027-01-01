import ActualOldNativeSixPhysicalCorrectionPrice432
import OriginalActualPhysicalRowsBuild851
import Mathlib.Tactic.FieldSimp

/-! Actual original coarse carry, with both retained physical components.
The direct curvature component has squared norm bounded by the same
whole group chord, and the second component carries its exact selector.
The clipping condition cdc≤2bc makes the carry square a true local
coarse-base currency, including the large chord case. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators
open Matrix

theorem actualOldNativeClippedClampPrice432 (c b t r:ℝ)
    (hc:0≤c)(ht:0≤t)(hr:0≤r)(hcb:c≤2*b):
    (clamp t r)^2*(c*r^2)≤2*clipped c b t r := by
  by_cases hzero:r=0
  · simp [clamp,clipped,hzero,ht]
  by_cases hrt:r≤t
  · have hrp:0<r:=lt_of_le_of_ne hr (Ne.symm hzero)
    have hdiv:1≤t/r:=(le_div_iff₀ hrp).mpr (by simpa using hrt)
    simp [clamp,clipped,hzero,hrt,min_eq_left hdiv] <;> linarith
  · have hrp:0<r:=lt_of_le_of_ne hr (Ne.symm hzero)
    have htr:t/r≤1:=(div_le_iff₀ hrp).mpr (by simpa using le_of_lt (lt_of_not_ge hrt))
    have hb:0≤b:=by linarith
    have h1:c*t^2≤2*b*t^2:=mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
    have h2: t*t≤t*r:=mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hrt)) ht
    have h3:2*b*(t*t)≤2*b*(t*r):=mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4:(t/r)^2*(c*r^2)=c*t^2:=by field_simp <;> ring
    rw [clamp,if_neg hzero,min_eq_right htr,clipped,if_neg hrt,h4]
    nlinarith

variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]

theorem actualOldNativeSixCarryBasePrice432 (D:Rows F B C K)
    (hc:0≤D.cdc)(ht:0≤D.tc)(hcb:D.cdc≤2*D.bc)
    (hr:∀q:C,0≤D.rc q)
    (hf:∀q:C,(∑c:Fin 3,(D.coarse (q,0,c))^2)≤D.cdc*(D.rc q)^2)
    (q:C):
    (∑i:Fin 2, ∑c:Fin 3,(carry D (q,i,c))^2)≤2*coarseBase D q := by
  have hfirst : (∑c:Fin 3,(carry D (q,0,c))^2)≤2*clipped D.cdc D.bc D.tc (D.rc q) := by
    calc
      _ = (clamp D.tc (D.rc q))^2*(∑c:Fin 3,(D.coarse (q,0,c))^2) := by
        simp only [carry,coarseCarry,if_true,mul_pow,Finset.mul_sum]
      _ ≤ (clamp D.tc (D.rc q))^2*(D.cdc*(D.rc q)^2) :=
        mul_le_mul_of_nonneg_left (hf q) (sq_nonneg _)
      _ ≤ _ :=actualOldNativeClippedClampPrice432 _ _ _ _ hc ht (hr q) hcb
  rw [Fin.sum_univ_two,coarseBase]
  by_cases hm:D.maskc q
  · simp [carry,coarseCarry,hm] at *
    nlinarith
  · simp [carry,coarseCarry,hm] at *
    nlinarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSixCarryBasePrice432
