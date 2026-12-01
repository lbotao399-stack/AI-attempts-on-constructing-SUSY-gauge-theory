import YM.Next.STATIONARY.OneLoop.MomentumIntegral
import YM.Next.STATIONARY.Level.Recurse

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix Finset
open scoped Topology BigOperators

/-- Read the zero alias of the folded matrix at the rescaled, generally
complex, external momentum. This works on the full unfolded strip. -/
theorem unfolded_invertibility {α : Type} [Fintype α] [DecidableEq α] (L : Side)
    {F : Momentum → CompM α α} {z : ℝ}
    (full : ∀ p ∈ strip z, IsUnit (furnish L F p).det)
    {k : Momentum} (hk : k ∈ strip (inch L*z)) : IsUnit (F k).det := by
  let p : Momentum := (L.val : ℂ) • k
  have hp : p ∈ strip z := by
    intro i
    have h := mul_lt_mul_of_pos_left (hk i) (side_pos L)
    simpa [p, Pi.smul_apply, smul_eq_mul, Complex.mul_im, abs_mul, inch, side_ne,
      ← mul_assoc] using h
  have id_alias : aliasAt p (0 : Site L) = k := by
    simp [p, aliasAt, smul_smul]
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro v w same
  have embed := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (full p hp))
  have eqn : tiled p (0 : Site L) v = tiled p 0 w := by
    apply embed
    rw [furnish_gear, furnish_gear, id_alias, same]
  funext i
  have at_zero := congrFun eqn (0,i)
  simpa [tiled, Lattice.lift, mode] using at_zero

/-- The two original inverse suppliers give a fine-momentum width
proportional to the inverse block side, with coefficient selected before L. -/
theorem physical_fine_strip (G : Gauge) (σ C ε : ℝ)
    (hs : 0 < σ) (small : σ ≤ 1/128) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v ≤ σ ∧ ∀ (L : Side) (B : Bed) (p : Clip) (D t : ℝ) (T : KindF G),
      HouseWord G B p D ε t C (inch L) T → inch L*σ ≤ t →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i j, Firm (inch L*v) K (starTrack (amena (inch L) G T i j)) := by
  obtain ⟨a,_,ha,hσ,_,gauge⟩ := chillDais G hs small hC he
  obtain ⟨b,_,hb,_,_,ghost⟩ := chillThrone G
  let w := min a b
  have hw : 0 < w := lt_min ha hb
  have ws : w ≤ σ := (min_le_left ..).trans hσ
  refine ⟨w/4, by positivity, by linarith, ?_⟩
  intro L B p D t T house fits
  let r := inch L*w
  have hr : 0 < r := mul_pos (inch_pos L) hw
  have rt : r ≤ t := (mul_le_mul_of_nonneg_left ws (inch_pos L).le).trans fits
  have hg := gauge L B p D (fun i j => (house.metric i j).mono fits le_rfl) house.lower
  have x := massif_green house.amount.1 house.amount.2 house.phase house.prog
  have y := flake (G:=G) house.amount.1 house.amount.2
  have ga q (hq : q ∈ strip r) : IsUnit ((massif G (inch L) T).tab q).det := by
    rw [house.pact q (fun i => (hq i).trans_le rt)]
    exact unfolded_invertibility L hg.period (fun i => (hq i).trans_le
      (mul_le_mul_of_nonneg_left (min_le_left ..) (inch_pos L).le))
  have gh q (hq : q ∈ strip r) : IsUnit ((coring G (inch L)).tab q).det := by
    rw [flakeTabs house.amount.1 house.amount.2 q (fun i => (hq i).trans_le (rt.trans house.phase))]
    exact unfolded_invertibility L (ghost L).period (fun i => (hq i).trans_le
      (mul_le_mul_of_nonneg_left (min_le_right ..) (inch_pos L).le))
  have width : inch L*(w/4) = r/4 := by dsimp [r]; ring
  rw [width]
  let c := ((1/2 : ℝ) : ℂ)
  choose U hU using fun i j => calm_into (((x.mono rt).estate hr ga) i j)
    (by positivity : 0 < r/4) (by linarith : r/4 < r/2)
  choose V hV using fun i j => calm_into (((y.mono (rt.trans house.phase)).estate hr gh) i j)
    (by positivity : 0 < r/4) (by linarith : r/4 < r/2)
  let cap i j := ‖c‖ * U i j + V i j
  have pos i j : 0 ≤ cap i j := add_nonneg (mul_nonneg (norm_nonneg _) (hU i j).budget_nonneg)
    (hV i j).budget_nonneg
  refine ⟨∑ i, ∑ j, cap i j, sum_nonneg (fun i _ => sum_nonneg (fun j _ => pos i j)), ?_⟩
  intro i j
  exact ((((Firm.const (by positivity : 0 < r/4) c).mul (hU i j)).sub (hV i j)).mono
    (by positivity) le_rfl ((single_le_sum (s:=univ) (fun j _ => pos i j) (mem_univ j)).trans
      (single_le_sum (s:=univ) (f:=fun i => ∑ j,cap i j) (fun i _ => sum_nonneg (fun j _ => pos i j))
        (mem_univ i))))

#print axioms unfolded_invertibility
#print axioms physical_fine_strip
end YM.OctoberShell
