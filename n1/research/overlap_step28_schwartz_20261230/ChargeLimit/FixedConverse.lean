import ChargeLimit.RowContinuation
import ChargeLimit.ChartChord

/-! Real covariance first recovers the fixed-order comparison on
one patch for all sufficiently small angles. Euclidean chords
propagate it to all points of the overlap. -/
noncomputable section
open Paper Complex Filter Metric
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {k : ℕ} {D : Data}

lemma move_joint (k : ℕ) :
    Continuous (fun p : ℂ × Points k => Wedge.move p.1 (euclidean p.2)) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro μ
  fin_cases μ <;> simp [Wedge.move,Wedge.motion,euclidean] <;> fun_prop

lemma local_fixed (hd : Envelope D) (hr : RowChecks D.moment)
    (l : Fin k → Paper.Field) {z : ComplexPoints k} {r : ℝ} (h : 0 < r)
    (hs : ∀ s ∈ ball (0:ℂ) r, Wedge.move s z ∈ tube k)
    {s : ℂ} (hs' : s ∈ ball (0:ℂ) r) :
    D.extension l z = expanded D l s z := by
  have h0 := mem_ball_self (x:=(0:ℂ)) h
  have hz : z ∈ tube k := by simpa using hs 0 h0
  have ha : DifferentiableOn ℂ (fun s => expanded D l s z) (ball (0:ℂ) r) := by
    apply DifferentiableOn.fun_sum
    intro m _
    exact (Wedge.weight_analytic l m).differentiableOn.mul
      ((hd.regular.provides m).1.comp (Wedge.move_analytic z).differentiableOn hs)
  have ht : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
    exact ofReal_ne_zero.mpr (node_pos n).ne'
  have he : ∃ᶠ u in 𝓝[≠] (0:ℂ), (fun _ => D.extension l z) u = expanded D l u z :=
    ht.frequently (Eventually.of_forall (fun n => real_row hd hr l hz (node n))).frequently
  exact analyticOnNhd_const.eqOn_of_preconnected_of_frequently_eq
    (ha.analyticOnNhd isOpen_ball) (convex_ball (0:ℂ) r).isPreconnected h0 he hs'

lemma chamber_point (k : ℕ) : (chamber k).Nonempty := by
  refine ⟨fun a => WithLp.toLp 2 fun _ => -(a.val:ℝ),?_⟩
  intro i j hij
  exact neg_lt_neg (by exact_mod_cast hij : (i.val:ℝ) < j.val)

lemma prod_ball {Y : Type*} [TopologicalSpace Y] {x : Y}
    {S : Set (ℂ × Y)} (h : S ∈ 𝓝 ((0:ℂ),x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ v in 𝓝 x, ∀ s ∈ ball (0:ℂ) r, (s,v) ∈ S := by
  obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r,hr',?_⟩
  filter_upwards [hv] with v hv'
  exact fun s hh => he (show (s,v) ∈ U ×ˢ V from ⟨hs hh,hv'⟩)

lemma local_ball {x : Points k} (hx : x ∈ chamber k) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ v in 𝓝 x, ∀ s ∈ ball (0:ℂ) r,
      Wedge.move s (euclidean v) ∈ tube k := by
  have ho := (tube_open k).preimage (move_joint k)
  have hp := ho.mem_nhds (x:=((0:ℂ),x)) (by simpa using (chamber_iff _).mp hx)
  exact prod_ball hp

theorem recover_fixed (hd : Envelope D) (hr : RowChecks D.moment) (k : ℕ) :
    ∀ᶠ θ in 𝓝 (0:ℝ), ∀ l : Fin k → Paper.Field, FixedOrder D l θ := by
  obtain ⟨x,hx⟩ := chamber_point k
  obtain ⟨r,hr',hv⟩ := local_ball hx
  have ht : Tendsto angle (𝓝 0) (𝓝 0) := by
    have h : Continuous angle := by unfold angle; fun_prop
    simpa [angle] using h.tendsto 0
  filter_upwards [ht.eventually (ball_mem_nhds _ hr')] with θ hθ
  intro l y hy hy'
  have hw := (euclidean_window θ id y).mpr hy'
  rw [point_eq hd.regular l hy,← along_eq hd.regular _ _ _ _ hw]
  refine chord_identity ((tube_open k).inter (window_open θ id))
    (Chords.inter (tube_chords k) (window_chords θ id))
    ((hd.regular.provides l).1.mono Set.inter_subset_left)
    ((along_diff hd.regular l θ id).mono Set.inter_subset_right)
    ⟨(chamber_iff x).mp hx,hv.self_of_nhds _ hθ⟩ ?_ ⟨(chamber_iff y).mp hy,hw⟩
  filter_upwards [hv] with v hv'
  exact local_fixed hd hr l hr' hv' hθ

end ChargeLimit.Rotation
