import XuGap.ActualOriginalShortHolonomyOneHit
import XuGap.ActualOriginalShortHolonomyLogTail
namespace XuGap
noncomputable section
/-- Actual good branch: ordered unitary holonomy, exact principal
small-chart log series, and literal sum of signed link logarithms.
All residual after linearized curvature has at least two factors. -/
theorem actualShortHolonomyLogRemainder {R:Type} [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
    [CompleteSpace R] (l:List (R×R)) (logH:R)
    (h:∀ x∈l,‖x.2‖≤1∧‖x.2-1‖≤2*‖x.1‖∧‖x.2-1-x.1‖≤‖x.1‖^2)
    (hsmall:(l.map fun x=>‖x.1‖).sum≤1/8)
    (c:Nat→ℂ) (hc:∀ n,‖c n‖≤1/2)
    (hLog:logH=(l.map Prod.snd).prod-1+∑' n:Nat,c n • ((l.map Prod.snd).prod-1)^(n+2)):
    ‖logH-(l.map Prod.fst).sum‖≤4*((l.map fun x=>‖x.1‖).sum)^2:=by
  obtain ⟨hR,hP,hS⟩:=actualShortHolonomyOneHit l h
  let u:=(l.map Prod.snd).prod-1
  let s:=(l.map fun x=>‖x.1‖).sum
  have hs:0≤s:=(norm_nonneg _).trans hS
  have hu:‖u‖≤2*s:=hP
  have hsu:s≤1/8:=hsmall
  have hu4:‖u‖≤1/4:=by linarith
  have htail:=actualShortHolonomyLogTail u (by linarith : ‖u‖<1) c hc
  have hsq:‖u‖^2≤4*s^2:=by
    have hh:=pow_le_pow_left₀ (norm_nonneg u) hu 2
    convert hh using 1;ring
  have hBound:‖u‖^2/(2*(1-‖u‖))≤3*s^2:=by
    apply (div_le_iff₀ (by linarith : 0<2*(1-‖u‖))).mpr
    have ha:3/2≤2*(1-‖u‖):=by linarith
    have hb:=mul_le_mul_of_nonneg_left ha (show 0≤3*s^2 from mul_nonneg (by norm_num) (sq_nonneg _))
    nlinarith
  rw [hLog]
  change ‖u+(∑' n:Nat,c n • u^(n+2))-(l.map Prod.fst).sum‖≤4*s^2
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (by nlinarith [htail.trans hBound,hR])
#print axioms actualShortHolonomyLogRemainder
end
end XuGap
