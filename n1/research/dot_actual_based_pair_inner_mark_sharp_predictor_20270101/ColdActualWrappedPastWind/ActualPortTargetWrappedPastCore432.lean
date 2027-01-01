import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Literal target wrapping on Euclidean four-space, independent of
the physical gauge/Berezin object. Exact half-support geometry. -/
namespace Paper
open scoped Classical BigOperators SchwartzMap
noncomputable section
set_option maxHeartbeats 400000
abbrev ActualPortWrappedSpace432:=EuclideanSpace ℝ (Fin 4)
def actualPortTargetWrapped432(d:ℝ)(even:Bool)(f:ActualPortWrappedSpace432→ℂ)(y:ActualPortWrappedSpace432):ℂ:=
  ∑' m:Fin 4→ℤ,
    if decide (Even (∑ μ,m μ))=even then
      f (y+d • (WithLp.toLp 2 fun μ=>(m μ:ℝ):ActualPortWrappedSpace432)) else 0

theorem actualPortTargetWrappedPastSupport432(d:ℝ)(hd:0<d)(even:Bool)
    (f:ActualPortWrappedSpace432→ℂ)(hf:∀x,f x≠0→-d/2<x 3 ∧ x 3<0)
    (y:ActualPortWrappedSpace432)(hyL:-d/2≤y 3)(hyR:y 3≤d/2)
    (h:actualPortTargetWrapped432 d even f y≠0): -d/2<y 3 ∧ y 3<0:=by
  by_contra hbad
  apply h
  unfold actualPortTargetWrapped432
  have he:∀m:Fin 4→ℤ,
      f (y+d • (WithLp.toLp 2 fun μ=>(m μ:ℝ):ActualPortWrappedSpace432))=0:=by
    intro m
    by_contra hm
    have hp:=hf _ hm
    change -d/2<y 3+d*(m 3:ℝ) ∧ y 3+d*(m 3:ℝ)<0 at hp
    have hz:m 3=0:=by
      by_contra hn
      by_cases hpos:0<m 3
      · have h₁:1≤(m 3:ℝ):=by exact_mod_cast (show 1≤m 3 by omega)
        have hd₁:=mul_le_mul_of_nonneg_left h₁ hd.le
        nlinarith [hp.2]
      · have h₁:(m 3:ℝ)≤ -1:=by exact_mod_cast (show m 3≤ -1 by omega)
        have hd₁:=mul_le_mul_of_nonneg_left h₁ hd.le
        nlinarith [hp.1]
    rw [hz,Int.cast_zero,mul_zero,add_zero] at hp
    exact hbad hp
  simp only [he,ite_self,tsum_zero]

end
end Paper
#print axioms Paper.actualPortTargetWrappedPastSupport432
