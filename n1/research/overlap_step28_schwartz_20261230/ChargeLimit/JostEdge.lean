import ChargeLimit.JostLimit
import ChargeLimit.JostLocality
import ChargeLimit.BoostPath
import ChargeLimit.RapidContinuation

/-! Equality of moduli at opposite quarter turns, from locality at
positive separation and the actual distributional boundary theorem. -/
noncomputable section
open Paper Filter Complex
open scoped Topology
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ} {a : ℝ}
  (x : Vacua.Fixed W) {b : Bool} {y : Points k}

lemma shift_joint (k : ℕ) : Continuous fun r : ℝ × Points k => shifted r.1 r.2 := by
  unfold shifted
  apply continuous_pi
  intro i
  apply continuous_pi
  intro μ
  split <;> fun_prop

theorem edge_limit (hs : SpectrumCondition T) (ha : a ≠ 0) (hy : y ∈ region k b)
    (l : Fin k → Paper.Field) (u : ℂ) :
    Tendsto (fun n => reading W (gamma W a x u) (tuple l (probes y n))) atTop
      (𝓝 (factor b l * value W a x (reflect ∘ l) (turn b y) (u - quarter b))) := by
  let F := amplitude W (gamma W a x (u-quarter b)) (reflect ∘ l)
  let g (r : ℝ × Points k) := move (quarter b) (shifted r.1 r.2)
  have hc : Continuous g := (move_continuous _).comp (shift_joint k)
  have hf : ContinuousAt F (g (0,y)) :=
    (amplitude_analytic W hs _ _).continuousOn.continuousAt
      ((tube_open _).mem_nhds (turn_inside hy))
  apply probe_limit (amplitude_boundary W hs (gamma W a x u) l)
    ((region_open k b).mem_nhds hy) (fun p => factor b l * F (g p))
    (continuousAt_const.mul (hf.comp hc.continuousAt))
  intro t ht v hv
  exact turn_value W x hs ha b l u (path_inside hv ht)

theorem edge_swap (hs : SpectrumCondition T) (ha : a ≠ 0) (hy : y ∈ region k b)
    (l : Fin k → Paper.Field) (u : ℂ) :
    ‖value W a x l (turn b y) (u - quarter b)‖ =
      ‖value W a x (rev l) (turn (!b) (rev y)) (u + quarter b)‖ := by
  let m := reflect ∘ l
  have he : reflect ∘ m = l := funext fun i => involution _
  have hr : reflect ∘ rev m = rev l := funext fun i => involution _
  have hf := (edge_limit W x hs ha hy m u).norm
  have hg := (edge_limit W x hs ha (rev_region hy) (rev m) u).norm
  rw [norm_mul,factor_norm,one_mul,he] at hf
  rw [norm_mul,factor_norm,one_mul,hr,quarter_flip,sub_neg_eq_add] at hg
  refine tendsto_nhds_unique_of_eventuallyEq hf hg ?_
  filter_upwards [probes_apart hy] with n hn
  exact reading_reverse W _ m _ hn

end ChargeLimit.Wedge
