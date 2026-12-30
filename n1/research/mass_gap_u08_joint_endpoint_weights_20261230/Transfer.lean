import Endpoint.Face

/-! Return each forgotten endpoint before taking the norm. Keep the full additive row comparison error separate. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {ι : Type} [DecidableEq ι]
variable {β E : Type} [Fintype ι] [Fintype β]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Y : (ι → β) → E) (f : (ι → Option β) → ℂ)
variable {m d R n o W : ℝ} {t : β}

variable (H : ∀ s ∈ sublists ι, Face Y f t s m d R n o W)

def deviation := ‖test Y f - f (fun _ => none) • ∑ z, Y z‖

def loss := ∑ a : ↥(sublists ι), (H a a.property).loss Y f

def budget (ι : Type) [Fintype ι] [DecidableEq ι] (W : ℝ) :=
  ((sublists ι).card : ℝ) * W

theorem face_price (hn : 0 ≤ n) :
    deviation Y f ≤ budget ι W * (n + allowance m d R n o) + loss Y f H := by
  refine (difference_bound Y f t).trans ?_
  rw [sum_subtype (sublists ι) (p := fun s => s ∈ sublists ι) (fun _ => Iff.rfl)]
  refine (sum_le_sum fun (i : ↥(sublists ι)) _ => (H i i.property).cap_sum Y f hn).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,budget,
    ← mul_assoc]
  rfl

def excess (x r : ℝ) := max (x-r) 0

theorem face_divided (hw : 0 ≤ W) (hm : 0 < m) (hd : 0 ≤ d) (hn : 0 < n) (ho : 0 ≤ o) :
    m * ((excess (deviation Y f) (loss Y f H))^2/n) ≤
      2*(budget ι W)^2 * (m*n + 2*d*R^2*o) := by
  refine base_price hm hn (le_max_right _ _) ?_
    (allowance_square (R:=R) hm hd hn.le ho).le
  exact max_le (sub_le_iff_le_add.mpr (face_price Y f H hn.le))
    (mul_nonneg (by unfold budget; positivity) (add_nonneg hn.le (Real.sqrt_nonneg _)))

#print axioms Endpoint.deviation
#print axioms Endpoint.loss
#print axioms Endpoint.budget
#print axioms Endpoint.face_price
#print axioms Endpoint.excess
#print axioms Endpoint.face_divided

end Endpoint
end
