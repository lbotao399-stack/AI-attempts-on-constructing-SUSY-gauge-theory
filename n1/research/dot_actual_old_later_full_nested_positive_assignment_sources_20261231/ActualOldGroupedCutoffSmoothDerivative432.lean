import ActualOldGroupedRotorLocalPriceFromBounds432
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Literal original smooth whole-block radial cutoff derivative
constant. The actual expNegInvGlue C∞ theorem, nonzero
denominator and fixed compact transition interval supply one
finite bound M_k before any gauge field/period is chosen. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open Filter
noncomputable section

def actualOldGroupedCutLo432(k:ℕ):ℝ:=12*(1023/1024:ℝ)^(2*k)
def actualOldGroupedCutHi432(k:ℕ):ℝ:=48*(1023/1024:ℝ)^(2*k)

theorem actualOldGroupedCutLo_lt_Hi432 (k:ℕ):
    actualOldGroupedCutLo432 k<actualOldGroupedCutHi432 k:=by
  unfold actualOldGroupedCutLo432 actualOldGroupedCutHi432
  have h:0<(1023/1024:ℝ)^(2*k):=by positivity
  linarith

theorem actualOldGroupedCutDenom_pos432(k:ℕ)(s:ℝ):
    0<expNegInvGlue (actualOldGroupedCutHi432 k-s)+
      expNegInvGlue (s-actualOldGroupedCutLo432 k):=by
  have hab:=actualOldGroupedCutLo_lt_Hi432 k
  have h0:∀x:ℝ,0≤expNegInvGlue x:=by
    intro x
    unfold expNegInvGlue
    split <;> positivity
  have hp:∀x>0,0<expNegInvGlue x:=by
    intro x hx
    simp [expNegInvGlue,hx,Real.exp_pos]
  by_cases h:s<actualOldGroupedCutHi432 k
  · exact add_pos_of_pos_of_nonneg (hp _ (sub_pos.mpr h)) (h0 _)
  · exact add_pos_of_nonneg_of_pos (h0 _) (hp _ (by linarith))

theorem actualOldGroupedCutoff_contDiff432(k:ℕ):ContDiff ℝ ⊤ (actualOldGroupedCutoff k):=by
  let a:=actualOldGroupedCutLo432 k
  let b:=actualOldGroupedCutHi432 k
  have hA:ContDiff ℝ ⊤ (fun s:ℝ=>expNegInvGlue (b-s)):=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hB:ContDiff ℝ ⊤ (fun s:ℝ=>expNegInvGlue (s-a)):=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  change ContDiff ℝ ⊤ (fun s:ℝ=>expNegInvGlue (b-s)/(expNegInvGlue (b-s)+expNegInvGlue (s-a)))
  exact hA.div (hA.add hB) (fun s=>(actualOldGroupedCutDenom_pos432 k s).ne')

/-- Outside the actual fixed transition the derivative is
identically zero; the endpoints remain in the compact
interval used for the global constant. -/
theorem actualOldGroupedCutoff_derivOutside432(k:ℕ)(s:ℝ)
    (h:s<actualOldGroupedCutLo432 k ∨ actualOldGroupedCutHi432 k<s):
    deriv (actualOldGroupedCutoff k) s=0:=by
  rcases h with h|h
  · have he:actualOldGroupedCutoff k=ᶠ[𝓝 s] (fun _=>1):=by
      filter_upwards [gt_mem_nhds h] with z hz
      exact actualOldGroupedCutoffOne k z hz.le
    rw [he.deriv_eq]
    simp
  · have he:actualOldGroupedCutoff k=ᶠ[𝓝 s] (fun _=>0):=by
      filter_upwards [lt_mem_nhds h] with z hz
      exact (actualOldGroupedCutoff_range432 k z).2.2 hz.le
    rw [he.deriv_eq]
    simp

/-- True fixed actual cutoff derivative constant, independent
of n or any gauge field or selected chart. -/
theorem actualOldGroupedCutoff_derivativeBound432(k:ℕ):
    ∃M:ℝ,0≤M∧∀s:ℝ,|deriv (actualOldGroupedCutoff k) s|≤M:=by
  let a:=actualOldGroupedCutLo432 k
  let b:=actualOldGroupedCutHi432 k
  have hc:Continuous (fun s=>|deriv (actualOldGroupedCutoff k) s|):=
    ((actualOldGroupedCutoff_contDiff432 k).continuous_deriv (by simp)).abs
  have hC:IsCompact ((fun s=>|deriv (actualOldGroupedCutoff k) s|) '' Set.Icc a b):=
    isCompact_Icc.image hc
  obtain ⟨M,hM⟩:=hC.bddAbove
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro s
  by_cases hs:s∈Set.Icc a b
  · exact (hM (Set.mem_image_of_mem _ hs)).trans (le_max_right _ _)
  · rw [actualOldGroupedCutoff_derivOutside432 k s (by simpa [a,b,Set.mem_Icc,not_and_or,not_le] using hs),abs_zero]
    exact le_max_left _ _

end
end XuGap.ActualMicroscopicRowsU01
