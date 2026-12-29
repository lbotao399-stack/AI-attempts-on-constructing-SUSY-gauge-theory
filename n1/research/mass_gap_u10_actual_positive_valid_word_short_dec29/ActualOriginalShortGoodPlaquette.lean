import XuGap.ActualOriginalShortHolonomyLogRemainder
import XuGap.ActualOriginalShortLinkExpTail
import XuGap.ActualOriginalShortLogCoeff
import XuGap.ActualOriginalShortUnitaryBound
import Mathlib.Algebra.Order.BigOperators.Group.List
namespace XuGap
noncomputable section
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
/-- Actual good plaquette or ordered unitary path in its color Hilbert
space. Every link is the true exp of its signed chart logarithm.
The principal log is identified with its literal small branch series;
the remainder of the actual ordered product is bounded quadratically.
No independent link Taylor or coefficient norm assumption. -/
theorem actualShortGoodPlaquette (l:List ((H→L[ℂ]H)×(H→L[ℂ]H))) (logH:H→L[ℂ]H)
    (hU:∀ x∈l,x.2∈unitary (H→L[ℂ]H))
    (hExp:∀ x∈l,x.2=NormedSpace.exp ℂ x.1)
    (hsmall:(l.map fun x=>‖x.1‖).sum≤1/8)
    (hLog:logH=(l.map Prod.snd).prod-1+∑' n:Nat,((-1:ℂ)^(n+3)/((n+2:Nat):ℂ)) • ((l.map Prod.snd).prod-1)^(n+2)):
    ‖logH-(l.map Prod.fst).sum‖≤4*((l.map fun x=>‖x.1‖).sum)^2:=by
  apply actualShortHolonomyLogRemainder l logH _ hsmall _ actualShortLogCoeff hLog
  intro x hx
  have hn:‖x.1‖≤(l.map fun x=>‖x.1‖).sum:=
    List.single_le_sum (fun a ha=>by
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      exact norm_nonneg _) _ (List.mem_map_of_mem hx)
  have hn1:‖x.1‖≤1/2:=by linarith
  have hr:‖x.2-1-x.1‖≤‖x.1‖^2:=by rw [hExp x hx]; exact actualShortLinkExpTail _ hn1
  refine ⟨actualShortUnitaryBound _ (hU x hx),?_,hr⟩
  rw [show x.2-1=(x.2-1-x.1)+x.1 by abel]
  exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg x.1,mul_nonneg (norm_nonneg x.1) (show 0≤1-‖x.1‖ by linarith)])
#print axioms actualShortGoodPlaquette
end
end XuGap
