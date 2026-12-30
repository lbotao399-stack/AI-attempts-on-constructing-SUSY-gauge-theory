import OriginalActualMixedHeldRatio432
import Mathlib.Tactic
noncomputable section
namespace XuGap.OriginalActualAtomCost432
open OriginalActualMixedHeldRatio432 OriginalActualHeldMixedBell432
variable {M:Type*}
def atomCost (l:List M)(B:ℝ):ℝ:=
  max 1 (((partitions l).length:ℝ)*B^l.length*(l.length.factorial:ℝ))

theorem actual_atom_normalized_price
    (f:List M→ℂ)(l:List M)(B x P:ℝ)(hB:1≤B)(hx:0≤x)(hx1:x≤1)(hP:0≤P)
    (h0:‖f []‖≤x^2*P)(h:∀L∈partitions l,∀p∈L,‖f p‖≤B*(x^2*P)):
    ‖ratioJet f l‖/atomCost l B≤x*Real.exp (2*x*P):=by
  have hc:0<atomCost l B:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply (div_le_iff₀ hc).mpr
  by_cases hl:l=[]
  · subst l
    apply (actual_ratioJet_empty_price f x P hx hx1 hP h0).trans
    exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  · apply (actual_ratioJet_nonempty_price f l hl x P B hx hx1 hP hB h0 h).trans
    have hp:0≤x*Real.exp (2*x*P):=by positivity
    have hb:=mul_le_mul_of_nonneg_left (le_max_right (1:ℝ)
        (((partitions l).length:ℝ)*B^l.length*(l.length.factorial:ℝ))) hp
    unfold atomCost
    convert hb using 1; ring

end XuGap.OriginalActualAtomCost432
#print axioms XuGap.OriginalActualAtomCost432.actual_atom_normalized_price
