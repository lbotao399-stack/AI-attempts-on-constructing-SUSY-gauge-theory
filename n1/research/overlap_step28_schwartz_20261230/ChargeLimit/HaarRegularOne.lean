import ChargeLimit.HaarJacobian

/-! One-link transport conditions on a pair of fixed closed balls. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

def OK (p : SU2 × Vec) :=
  DifferentiableAt ℝ (offset p.1) p.2 ∧ ContinuousAt (Function.uncurry offset) p ∧
  ContinuousAt (Function.uncurry value) p ∧ 0 < value p.1 p.2 ∧
  log (link p.2) = p.2 ∧ p.1 * link (offset p.1 p.2) = link p.2

lemma ok : ∀ᶠ p in 𝓝 ((1:SU2),(0:Vec)), OK p := by
  let F (q : SU2 × Vec) := ((q.1⁻¹).val,q.2)
  have hc : Continuous F :=
    (continuous_subtype_val.comp continuous_fst.inv).prodMk continuous_snd
  have h0 : F (1,0) = (1,0) := by simp [F]
  have ht := hc.tendsto (1,0)
  rw [h0] at ht
  have hh := J_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(1:ENat))))
  have hu := smooth_one.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(1:ENat))))
  have hj := hh.continuousAt.eventually_ne (show J (1,0) ≠ 0 by rw [J_zero]; exact one_ne_zero)
  have hd : Continuous (fun p : SU2 × Vec => p.1⁻¹ * link p.2) :=
    continuous_fst.inv.mul (Chart.Coordinates.link_continuous.comp continuous_snd)
  have hw := hd.tendsto (1,0)
  simp only [Chart.link_zero,inv_one,one_mul] at hw
  filter_upwards [ht.eventually (hu.eventually (by norm_num)),ht.eventually (hh.eventually
    (by norm_num)),ht.eventually hj,hw.eventually Chart.Coordinates.link_read,
    (continuous_snd.tendsto ((1:SU2),(0:Vec))).eventually Chart.Coordinates.read_link]
    with p hp hq hn he hr
  refine ⟨?_,hp.continuousAt.comp (f:=F) (x:=p) hc.continuousAt,
    (hq.continuousAt.comp (f:=F) (x:=p) hc.continuousAt).abs,abs_pos.mpr hn,hr,?_⟩
  · exact (hp.differentiableAt one_ne_zero).comp p.2 (f:=fun v => ((p.1⁻¹).val,v))
      (by fun_prop)
  rw [offset_eq,he,mul_inv_cancel_left]

lemma radii : ∃ a : ℝ, 0 < a ∧ ∀ g ∈ closedBall (1:SU2) a, ∀ w ∈ closedBall (0:Vec) a,
    OK (g,w) := joint ok

end ChargeLimit.LocalHaar
