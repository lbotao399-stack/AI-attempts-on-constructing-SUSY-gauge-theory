import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace XuGap
/-- Actual ordered unitary path, signed small logarithms A and link
matrices U. Given the elementary local exponential residual,
unitary contractions preserve the nonlinear one-hit bound through
the whole original path with no commutation assumption. -/
theorem actualShortHolonomyOneHit {R:Type} [NormedRing R] [NormOneClass R]
    (l:List (R×R))
    (h:∀ x∈l,‖x.2‖≤1∧‖x.2-1‖≤2*‖x.1‖∧‖x.2-1-x.1‖≤‖x.1‖^2):
    ‖(l.map Prod.snd).prod-1-(l.map Prod.fst).sum‖≤((l.map fun x=>‖x.1‖).sum)^2 ∧
      ‖(l.map Prod.snd).prod-1‖≤2*(l.map fun x=>‖x.1‖).sum∧
      ‖(l.map Prod.fst).sum‖≤(l.map fun x=>‖x.1‖).sum :=by
  induction l with
  | nil=>simp
  | cons x l ih=>
    have hx:=h x (by simp)
    obtain ⟨hR,hP,hS⟩:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    have hA:0≤(l.map fun x=>‖x.1‖).sum:=(norm_nonneg _).trans hS
    refine ⟨?_,?_,?_⟩
    · rw [show x.2*(l.map Prod.snd).prod-1-(x.1+(l.map Prod.fst).sum)=
        x.2*((l.map Prod.snd).prod-1-(l.map Prod.fst).sum)+(x.2-1)*(l.map Prod.fst).sum+(x.2-1-x.1) by noncomm_ring]
      have h1:‖x.2*((l.map Prod.snd).prod-1-(l.map Prod.fst).sum)‖≤((l.map fun x=>‖x.1‖).sum)^2:=
        (norm_mul_le _ _).trans (by simpa only [one_mul] using (
          mul_le_mul hx.1 hR (norm_nonneg _) zero_le_one))
      have h2:‖(x.2-1)*(l.map Prod.fst).sum‖≤2*‖x.1‖*(l.map fun x=>‖x.1‖).sum:=
        (norm_mul_le _ _).trans (mul_le_mul hx.2.1 hS (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)))
      have hsum:‖x.2*((l.map Prod.snd).prod-1-(l.map Prod.fst).sum)+(x.2-1)*(l.map Prod.fst).sum+(x.2-1-x.1)‖≤
        ‖x.2*((l.map Prod.snd).prod-1-(l.map Prod.fst).sum)‖+‖(x.2-1)*(l.map Prod.fst).sum‖+‖x.2-1-x.1‖:=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      nlinarith [hx.2.2]
    · rw [show x.2*(l.map Prod.snd).prod-1=x.2*((l.map Prod.snd).prod-1)+(x.2-1) by noncomm_ring]
      have h1:‖x.2*((l.map Prod.snd).prod-1)‖≤2*(l.map fun x=>‖x.1‖).sum:=
        (norm_mul_le _ _).trans (by simpa only [one_mul] using (
          mul_le_mul hx.1 hP (norm_nonneg _) zero_le_one))
      exact (norm_add_le _ _).trans (by linarith [hx.2.1])
    · exact (norm_add_le _ _).trans (add_le_add_left hS _)
#print axioms actualShortHolonomyOneHit
end XuGap
