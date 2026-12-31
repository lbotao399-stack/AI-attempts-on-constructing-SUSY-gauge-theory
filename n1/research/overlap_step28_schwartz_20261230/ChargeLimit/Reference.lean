import ChargeLimit.ClockTransfer
import ChargeLimit.Infrared

/-! Two fixed scalar measurements suffice. The fixed index 11 means
spatial width 12. Necessity is proved with the same test as sufficiency. -/
noncomputable section
open Paper Filter MeasureTheory Metric
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical.Cells
open Paired

def τ := (unitBump ℝ).normed volume

lemma standard_eq (m : ℕ) (x : X) :
    standard m x = (↑(τ (x 3) * unitBump Spatial (footprint m x)):ℂ) := rfl

lemma standard_time (t : ℝ) : standard.factors.t t = τ t := by
  have he := standard.factors.eqn 0 (atTime t)
  have h0 : unitBump Spatial 0 = 1 := (unitBump Spatial).eventuallyEq_one.self_of_nhds
  have hf := standard.factors.flat.self_of_nhds
  simpa [standard_eq,h0,hf] using (congrArg Complex.re he).symm

lemma τ_zero {t : ℝ} (ht : 2 < |t|) : τ t = 0 := by
  have h : (unitBump ℝ).rOut ≤ dist t 0 := by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact ht.le
  rw [τ,ContDiffBump.normed_def,(unitBump ℝ).zero_of_le_dist h,zero_div]

lemma standard_support : Within 0 4 (tile standard) := by
  have hs : Function.support (tile standard) ⊆ {x : X | ‖x‖ ≤ 4} := by
    intro x hx
    have ht : |x 3| ≤ 2 := by
      by_contra! hh
      exact hx (by rw [tile_apply,standard_time,τ_zero hh,zero_mul,Complex.ofReal_zero])
    have hb : ‖space x‖ ≤ 2 := by
      apply θ_bound
      exact fun he => hx (by rw [tile_apply,he,mul_zero,Complex.ofReal_zero])
    have hn (i : Fin 4) : ‖x i‖ ≤ 2 := by
      cases i using Fin.lastCases with
      | last => rw [Real.norm_eq_abs]; exact ht
      | cast i => exact (norm_le_pi_norm (space x) i).trans hb
    change ‖x‖ ≤ 4
    apply le_of_sq_le_sq _ (by norm_num)
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum (s:=Finset.univ)
      fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hn i) 2).trans ?_
    norm_num
  intro x hx
  rw [point_zero,sub_zero]
  exact closure_minimal hs (isClosed_le continuous_norm continuous_const) hx

lemma standard_inner {m : ℕ} (hm : 11 ≤ m) {x : X} (hx : ‖space x‖ < 11) :
    standard m x = (τ (x 3):ℂ) := by
  have he : footprint m x ∈ closedBall (0:Spatial) (unitBump Spatial).rIn := by
    rw [mem_closedBall,dist_zero_right,footprint,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (length_pos m).le),← div_eq_inv_mul]
    change ‖space x‖ / length m ≤ 1
    rw [div_le_one (length_pos m)]
    unfold length
    have : (11:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [standard_eq,(unitBump Spatial).one_of_mem_closedBall he,mul_one]

variable {T : QuantumTheory} {z y : ℂ}

/-- A real vacuum expectation at fixed finite supports. This is a
continuum test, not an exact finite-spacing supersymmetry identity. -/
def reading (P : Paired T) (W : Kinematics T) : ℝ :=
  (⟪T.vacuum,((P.right (tile standard) * P.left (standard 11) +
    P.left (standard 11) * P.right (tile standard)) (vacuum W):T.H)⟫_ℂ).re

lemma reference_plateau (P : Paired T) (W : Kinematics T) {m : ℕ} (hm : 11 ≤ m) :
    ⟪P.Xv W (tile standard),P.Xv W (standard m)⟫_ℝ = reading P W := by
  have hs : Outside 11 2 (standard m - standard 11) := by
    apply outside_of_bounds
    · intro x hx
      rw [sub_apply,standard_inner hm hx,standard_inner le_rfl hx,sub_self]
    · intro x hx
      simp [standard_eq,τ_zero hx]
  have hz := P.orthogonal W _ _
    (P.odd.annulus P.oddStar W hs standard_support (by norm_num))
  rw [map_sub,inner_sub_right,sub_eq_zero] at hz
  exact hz.trans (P.anticommutator W _ _)

/-- The reference reading equals the local anticommutator with any
allowed clock and plateau, once the cutoff has cleared the cell. -/
theorem all_clocks (W : Kinematics T) (c : conserved T z y) (α : Fin 2) (h : Profile) :
    ∀ᶠ m in atTop, ⟪(currents W z y α).Xv W (tile h),
      (currents W z y α).Xv W (h m)⟫_ℝ = reading (currents W z y α) W := by
  filter_upwards [clocks W c α h standard,eventually_ge_atTop 11] with m he hm
  exact he.trans (reference_plateau _ _ hm)

theorem zero_cell_of_reading (W : Kinematics T) (c : conserved T z y) (α : Fin 2)
    (hz : reading (currents W z y α) W = 0) : ZeroCell (currents W z y α) W := by
  intro h
  filter_upwards [all_clocks W c α h] with m he
  rw [← (currents W z y α).anticommutator W,he,hz]

lemma reading_vacuum (W : Kinematics T) (P : Paired T)
    (hl : ∀ b : T.domain, Tendsto (fun n =>
      ⟪(b:T.H),(P.left (standard n) (vacuum W):T.H)⟫_ℂ) atTop (𝓝 0))
    (hr : ∀ b : T.domain, Tendsto (fun n =>
      ⟪(b:T.H),(P.right (standard n) (vacuum W):T.H)⟫_ℂ) atTop (𝓝 0)) :
    reading P W = 0 := by
  let f := tile standard
  have ht := (Complex.continuous_re.tendsto _).comp
    ((hl (P.left f (vacuum W))).add (hr (P.right f (vacuum W))))
  rw [zero_add,Complex.zero_re] at ht
  have hlim : Tendsto (fun n => ⟪P.Xv W f,P.Xv W (standard n)⟫_ℝ) atTop (𝓝 0) := ht
  have hx : Tendsto (fun _ : ℕ => reading P W) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 11] with n hn
    exact reference_plateau P W hn
  exact tendsto_nhds_unique tendsto_const_nhds hx

theorem reading_of_limits (W : Kinematics T) {c : conserved T z y} {Q S : Charge T}
    (a : LimitPair W c Q S) (α : Fin 2) : reading (currents W z y α) W = 0 := by
  obtain ⟨hq,hs⟩ := a.vacuum α (vacuum W) rfl
  apply reading_vacuum
  · intro b
    have ht := a.weak α (vacuum W) standard b
    rw [hq,inner_zero_right] at ht
    exact ht
  · intro b
    have ht := a.weakStar α (vacuum W) standard b
    rw [hs,inner_zero_right] at ht
    exact ht

/-- Necessary and sufficient, with *all* charge profiles in the
conclusion and only two fixed scalar equalities on the right. -/
theorem step28_iff (W : SectorBase T) (D : WordCore W) (c : conserved T z y) :
    (∃! pair : Charge T × Charge T, LimitPair (kinBase W) c pair.1 pair.2) ↔
    ∀ α, reading (currents (kinBase W) z y α) (kinBase W) = 0 := by
  constructor
  · rintro ⟨_,a,_⟩
    exact reading_of_limits (kinBase W) a
  · exact fun h => step28_of_zero_cell W D c fun α => zero_cell_of_reading (kinBase W) c α (h α)

end ChargeLimit.Physical.Cells
