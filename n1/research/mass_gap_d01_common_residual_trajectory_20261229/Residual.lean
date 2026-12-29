import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! The q-weighted velocity distinguishes the two corrected defects. -/

theorem current_decomposition {F A B q ξ J T r S : ℂ} (h : q ≠ 0)
    (g : q*A-F=J+T-S) (k : B-F+A=r*J) (u : ξ=J+T) :
    B = -T+(r-1)*J+(1-q⁻¹)*ξ+(1-q⁻¹)*F+q⁻¹*S := by
  have hS : S = J+T-q*A+F := by
    calc
      S = J+T-(J+T-S) := by ring
      _ = _ := by rw [← g]; ring
  calc
    B = r*J+F-A := by rw [← k]; ring
    _ = _ := by rw [u, hS]; field_simp; ring

theorem velocity_change {F A B q J T r S : ℂ} (g : q*A-F=J+T-S) (k : B-F+A=r*J) :
    B+(1-r)*J+T = S+(q-1)*A := by
  calc
    _ = (B-F+A-r*J)+(J+T-(q*A-F))+(q-1)*A := by ring
    _ = _ := by rw [g,k]; ring

def original (B J T r c f a : ℂ) := c*B+f-a+c*((1-r)*J+T)

theorem original_link {B J T r c f a q S A : ℂ} (h : B+(1-r)*J+T=S+(q-1)*A) :
    original B J T r c f a = c*S+(q-1)*(c*A+a)+f-q*a := by
  calc
    _ = c*(B+(1-r)*J+T)+f-a := by unfold original; ring
    _ = _ := by rw [h]; ring

theorem adjusted_link {B J T r c f a q S A : ℂ} (h : B+(1-r)*J+T=S+(q-1)*A) :
    original B J T r c f a + (1-q)*(c*A+a) = c*S+f-q*a := by
  rw [original_link h]; ring

theorem adjusted_estimate {c S f q a : ℂ} {e : ℝ}
    (hc : ‖c‖ ≤ 1) (hq : ‖q‖ ≤ 2) (hs : ‖S‖ ≤ e) (hf : ‖f‖ ≤ e) (ha : ‖a‖ ≤ e) :
    ‖c*S+f-q*a‖ ≤ 4*e := by
  have h := mul_le_mul hc hs (norm_nonneg _) zero_le_one
  have k := mul_le_mul hq ha (norm_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)
  have x := norm_add_le (c*S) f
  rw [norm_mul] at x
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  linarith

theorem force_response_cancellation {c m K R G : ℂ} (h : c^2=1-m) :
    c*(-K-R)+c*m*((2-m)*K+R)+(c*G+c^5*K+c^3*R)=c*G := by
  have k : m=1-c^2 := by rw [h]; ring
  rw [k]
  ring

theorem whole_mask (G Gplus Gminus fplus fminus a : ℂ) :
    (Gplus*fplus-Gminus*fminus)/(2*a)-G*((fplus-fminus)/(2*a)) =
    ((Gplus-G)*fplus-(Gminus-G)*fminus)/(2*a) := by
  simp only [div_eq_mul_inv]
  ring

#print axioms Overlap.CommonSea.current_decomposition
#print axioms Overlap.CommonSea.velocity_change
#print axioms Overlap.CommonSea.original
#print axioms Overlap.CommonSea.original_link
#print axioms Overlap.CommonSea.adjusted_link
#print axioms Overlap.CommonSea.adjusted_estimate
#print axioms Overlap.CommonSea.force_response_cancellation
#print axioms Overlap.CommonSea.whole_mask

end Overlap.CommonSea
