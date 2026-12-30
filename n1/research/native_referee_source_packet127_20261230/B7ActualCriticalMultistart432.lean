import OriginalGroupedHistory851
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic

noncomputable section
namespace OriginalActualCriticalMultistartCount432
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge

variable {J:Type*} [Fintype J] [DecidableEq J]

/-- Actual labelled source occurrences choose a matching start; no
unlabelled factorial or independent sampling. The empty word has max0. -/
def maxStart {N:ℕ}(t:J→Fin (N+1)):ℕ:=Finset.univ.sup (fun j=> (t j).val)

omit [DecidableEq J] in
theorem actualStartLeMax {N:ℕ}(t:J→Fin (N+1))(j:J):
    (t j).val≤maxStart t:=Finset.le_sup (f:=fun j=> (t j).val) (Finset.mem_univ j)

omit [DecidableEq J] in
theorem actualMaxStartBound {N:ℕ}(t:J→Fin (N+1)):maxStart t≤N:=by
  apply Finset.sup_le
  intro j _
  exact Nat.le_of_lt_succ (t j).isLt

def startFiber (N k:ℕ):Finset (J→Fin (N+1)):=
  Finset.univ.filter (fun t=>maxStart t=k)

theorem actualStartFiberCard (N k:ℕ):
    (startFiber (J:=J) N k).card≤(k+1)^Fintype.card J:=by
  classical
  let F : {t // t∈startFiber (J:=J) N k}→J→Fin (k+1) :=
    fun t j=>⟨(t.val j).val, by
      have ht: maxStart t.val=k:=(Finset.mem_filter.mp t.property).2
      have h:=actualStartLeMax t.val j
      omega⟩
  have hF : Function.Injective F:=by
    intro t u h
    apply Subtype.ext
    funext j
    apply Fin.ext
    have hh : (F t j).val=(F u j).val:=congrArg (fun z:Fin (k+1)=>z.val) (congrFun h j)
    exact hh
  have hc := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_fun] using hc

/-- Actual marked source after one gauge law integration has a
largest-start envelope; finite tuple count is derived, not assumed. -/
theorem actualFiniteMultistartEnvelope (N:ℕ)(F: (J→Fin (N+1))→ℝ)(E:ℕ→ℝ)
    (hE:∀ k,0≤E k)(hF:∀ t,F t≤E (maxStart t)):
    (∑ t,F t)≤∑ k∈Finset.range (N+1), ((k+1:ℕ):ℝ)^Fintype.card J*E k:=by
  classical
  have hmaps:∀ t∈(Finset.univ:Finset (J→Fin (N+1))),maxStart t∈Finset.range (N+1):=by
    intro t _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (actualMaxStartBound t))
  rw [←Finset.sum_fiberwise_of_maps_to hmaps F]
  apply Finset.sum_le_sum
  intro k _
  change ∑ t∈startFiber (J:=J) N k,F t≤_
  calc
    _≤∑ t∈startFiber (J:=J) N k,E k:=by
      apply Finset.sum_le_sum
      intro t ht
      have h: maxStart t=k:=(Finset.mem_filter.mp ht).2
      simpa [h] using hF t
    _=((startFiber (J:=J) N k).card:ℝ)*E k:=by simp
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (hE k)
      exact_mod_cast actualStartFiberCard (J:=J) N k

theorem actualPolynomialExpSummable (d:ℕ)(c:ℝ)(hc:0<c):
    Summable (fun k:ℕ=>((k+1:ℕ):ℝ)^d*Real.exp (-c*(k:ℝ))):=by
  have h:=Real.summable_pow_mul_exp_neg_nat_mul d hc
  have hs:Summable (fun k:ℕ=>( (k+1:ℕ):ℝ)^d*Real.exp (-c*((k+1:ℕ):ℝ))) :=
    (summable_nat_add_iff 1).2 h
  have hm:=hs.mul_left (Real.exp c)
  apply hm.congr
  intro k
  rw [mul_left_comm,←Real.exp_add]
  congr 1
  push_cast
  ring

theorem actualUniformMultistartEnvelope (N d:ℕ)(F:(J→Fin (N+1))→ℝ)(c C:ℝ)
    (hc:0<c)(hC:0≤C)
    (hF:∀ t,F t≤C*((maxStart t+1:ℕ):ℝ)^d*Real.exp (-c*(maxStart t:ℝ))):
    (∑ t,F t)≤C*∑' k:ℕ,((k+1:ℕ):ℝ)^(d+Fintype.card J)*Real.exp (-c*(k:ℝ)):=by
  classical
  let E:ℕ→ℝ:=fun k=>C*((k+1:ℕ):ℝ)^d*Real.exp (-c*(k:ℝ))
  have hE:∀ k,0≤E k:=fun k=>by dsimp [E];positivity
  apply (actualFiniteMultistartEnvelope N F E hE hF).trans
  calc
    _=C*∑ k∈Finset.range (N+1),((k+1:ℕ):ℝ)^(d+Fintype.card J)*Real.exp (-c*(k:ℝ)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [E]
      rw [pow_add]
      ring
    _≤_:=mul_le_mul_of_nonneg_left
      ((actualPolynomialExpSummable (d+Fintype.card J) c hc).sum_le_tsum _
        (fun _ _=>by positivity)) hC

variable {Ω:Type*} [MeasurableSpace Ω] {n:ℕ}[NeZero n]
/-- Literal actual same-history normalization: G_t includes the one
original gauge density and positive vacuum, and all t are finite
comparison rows on that same original draw. This integrates the
already established pointwise grouped multilinear bound. -/
theorem actualHistoryMultistartIntegrated (R:OriginalHistoryRoster Ω n)
    (β m:ℝ)(N d:ℕ)(c C:ℝ)
    (G:Ω→ℝ)(H:(J→Fin (N+1))→Ω→ℝ)
    (hZ:0<(denominator (n:=n) β m).re)
    (hc:0<c)(hC:0≤C)
    (hG:Integrable G R.drawMeasure)
    (hH:∀ t, Integrable (H t) R.drawMeasure)
    (hPoint:∀ ω,G ω≤∑ t,H t ω)
    (hCap:∀ t,(∫ ω,H t ω∂R.drawMeasure)/(denominator (n:=n) β m).re≤
      C*((maxStart t+1:ℕ):ℝ)^d*Real.exp (-c*(maxStart t:ℝ))):
    (∫ ω,G ω∂R.drawMeasure)/(denominator (n:=n) β m).re≤
      C*∑' k:ℕ,((k+1:ℕ):ℝ)^(d+Fintype.card J)*Real.exp (-c*(k:ℝ)):=by
  classical
  calc
    _≤(∫ ω,∑ t,H t ω∂R.drawMeasure)/(denominator (n:=n) β m).re:=
      div_le_div_of_nonneg_right
        (integral_mono hG (integrable_finsetSum _ (fun t _=>hH t)) hPoint) hZ.le
    _=∑ t,(∫ ω,H t ω∂R.drawMeasure)/(denominator (n:=n) β m).re:=by
      rw [integral_finsetSum _ (fun t _=>hH t),Finset.sum_div]
    _≤_:=actualUniformMultistartEnvelope N d _ c C hc hC hCap

end OriginalActualCriticalMultistartCount432
end
#print axioms OriginalActualCriticalMultistartCount432.actualStartLeMax
#print axioms OriginalActualCriticalMultistartCount432.actualMaxStartBound
#print axioms OriginalActualCriticalMultistartCount432.actualStartFiberCard
#print axioms OriginalActualCriticalMultistartCount432.actualFiniteMultistartEnvelope
#print axioms OriginalActualCriticalMultistartCount432.actualPolynomialExpSummable
#print axioms OriginalActualCriticalMultistartCount432.actualUniformMultistartEnvelope
#print axioms OriginalActualCriticalMultistartCount432.actualHistoryMultistartIntegrated
