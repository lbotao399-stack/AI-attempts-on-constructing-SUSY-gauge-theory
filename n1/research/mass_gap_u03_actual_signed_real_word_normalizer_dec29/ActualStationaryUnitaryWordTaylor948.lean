import XuGap.ActualStationaryUnitaryWordBounds948
import Mathlib.Analysis.Calculus.Taylor

/-! Actual word third-order remainder on a regular real segment.
The original ordered derivative functions provide the bound,
not an assumed whole-word derivative estimate. -/
noncomputable section
namespace XuGap.ActualStationaryUnitaryWordTaylor948
open Set
open XuGap.ActualStationaryUnitaryWordDerivs948 XuGap.ActualStationaryUnitaryWordBounds948
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

omit [NormOneClass A] in theorem within_jets (p:List (LinkJet (A:=A))) (r:ℝ) (hr:0<r)
    (h:∀ t∈Icc 0 r,∀ e∈p,HasDerivAt e.f (e.d1 t) t)
    (h1:∀ t∈Icc 0 r,∀ e∈p,HasDerivAt e.d1 (e.d2 t) t)
    (h2:∀ t∈Icc 0 r,∀ e∈p,HasDerivAt e.d2 (e.d3 t) t):
    EqOn (iteratedDerivWithin 1 (word p) (Icc 0 r)) (first p) (Icc 0 r) ∧
    EqOn (iteratedDerivWithin 2 (word p) (Icc 0 r)) (second p) (Icc 0 r) ∧
    EqOn (iteratedDerivWithin 3 (word p) (Icc 0 r)) (third p) (Icc 0 r) := by
  have hu:=uniqueDiffOn_Icc hr
  have e1:EqOn (iteratedDerivWithin 1 (word p) (Icc 0 r)) (first p) (Icc 0 r):=by
    intro t ht
    rw [show (1:ℕ)=0+1 by rfl,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    exact (word_deriv p t (h t ht)).hasDerivWithinAt.derivWithin (hu t ht)
  have e2:EqOn (iteratedDerivWithin 2 (word p) (Icc 0 r)) (second p) (Icc 0 r):=by
    intro t ht
    rw [show (2:ℕ)=1+1 by rfl,iteratedDerivWithin_succ,derivWithin_congr e1 (e1 ht)]
    exact (first_deriv p t (h t ht) (h1 t ht)).hasDerivWithinAt.derivWithin (hu t ht)
  have e3:EqOn (iteratedDerivWithin 3 (word p) (Icc 0 r)) (third p) (Icc 0 r):=by
    intro t ht
    rw [show (3:ℕ)=2+1 by rfl,iteratedDerivWithin_succ,derivWithin_congr e2 (e2 ht)]
    exact (second_deriv p t (h t ht) (h1 t ht) (h2 t ht)).hasDerivWithinAt.derivWithin (hu t ht)
  exact ⟨e1,e2,e3⟩

theorem actual_word_remainder (p:List (LinkJet (A:=A))) (r M:ℝ) (hr:0<r) (hM:0≤M)
    (hSmooth:ContDiffOn ℝ 3 (word p) (Icc 0 r))
    (h:∀ t∈Icc 0 r,∀ e∈p,HasDerivAt e.f (e.d1 t) t)
    (h1:∀ t∈Icc 0 r,∀ e∈p,HasDerivAt e.d1 (e.d2 t) t)
    (h2:∀ t∈Icc 0 r,∀ e∈p,HasDerivAt e.d2 (e.d3 t) t)
    (hf:∀ t∈Icc 0 r,∀ e∈p,‖e.f t‖≤1)
    (hd1:∀ t∈Icc 0 r,∀ e∈p,‖e.d1 t‖≤M)
    (hd2:∀ t∈Icc 0 r,∀ e∈p,‖e.d2 t‖≤M^2)
    (hd3:∀ t∈Icc 0 r,∀ e∈p,‖e.d3 t‖≤M^3)
    (t:ℝ) (ht:t∈Icc 0 r):
    ‖word p t-(word p 0+t • first p 0+(t^2/2) • second p 0)‖≤
      ((p.length:ℝ)*M)^3*t^3/2 := by
  obtain ⟨e1,e2,e3⟩:=within_jets p r hr h h1 h2
  have hz:(0:ℝ)∈Icc 0 r:=⟨le_rfl,hr.le⟩
  have hC (y:ℝ) (hy:y∈Icc 0 r):‖iteratedDerivWithin 3 (word p) (Icc 0 r) y‖≤((p.length:ℝ)*M)^3:=by
    rw [e3 hy]
    exact third_bound p y M hM (hf y hy) (hd1 y hy) (hd2 y hy) (hd3 y hy)
  have hh:=taylor_mean_remainder_bound (n:=2) hr.le hSmooth ht hC
  have he:taylorWithinEval (word p) 2 (Icc 0 r) 0 t=
      word p 0+t • first p 0+(t^2/2) • second p 0:=by
    rw [show (2:ℕ)=1+1 by rfl,taylorWithinEval_succ,show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval]
    rw [e1 hz,e2 hz]
    norm_num
    module
  rw [he] at hh
  simpa using hh

end XuGap.ActualStationaryUnitaryWordTaylor948
end
#print axioms XuGap.ActualStationaryUnitaryWordTaylor948.within_jets
#print axioms XuGap.ActualStationaryUnitaryWordTaylor948.actual_word_remainder
