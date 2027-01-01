import AffineLinks.Path

/-! A transverse square with two controlled boundary loops. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

theorem parallel_cost {a A b B : SU2} {e t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (bottom : gap a b ≤ e) (top : gap A B ≤ e) :
    ‖segment a A t - segment b B t‖ ≤ e := by
  have eq : segment a A t - segment b B t =
      blend (fundamental a-fundamental b) (fundamental A-fundamental B) t := by
    unfold segment blend
    module
  rw [eq]
  exact norm_blend bottom top ht

theorem square {a A b B c C d D : SU2} {e t r : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (h : r ≤ 1)
    (p : gap a A ≤ r) (q : gap b B ≤ r)
    (f : gap c C ≤ r) (g : gap d D ≤ r)
    (bottom : gap (a*b) (c*d) ≤ e) (top : gap (A*B) (C*D) ≤ e) :
    gap (point a A t * point b B t) (point c C t * point d D t) ≤ e+3*r^2/2 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (segment (a*b) (A*B) t) _).trans
  apply (add_le_add (ordered_cost a A b B t r ht h p q)
    (norm_sub_le_norm_sub_add_norm_sub _ (segment (c*d) (C*D) t) _)).trans
  rw [norm_sub_rev (segment (c*d) (C*D) t)]
  linarith [parallel_cost ht bottom top,ordered_cost c C d D t r ht h f g]

end AffineLinks

#print axioms AffineLinks.parallel_cost
#print axioms AffineLinks.square
