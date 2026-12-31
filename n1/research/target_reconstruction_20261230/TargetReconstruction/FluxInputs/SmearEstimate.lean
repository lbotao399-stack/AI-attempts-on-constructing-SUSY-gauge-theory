import TargetReconstruction.FluxInputs.SmearMatch
import TargetReconstruction.FluxInputs.SmearIntegral

namespace TargetReconstruction.Flux.Smear
open MeasureTheory Filter Complex Paper Donor Recon
open scoped Topology ContDiff
noncomputable section

variable {k m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {T : Theory V} {W : Family V} {o : Ops V} {J : V} {D : V →ₗ[ℂ] V}
  {z : Z k} {w : Z m} {h f : Test} {τ ρ R : ℝ}

/-- The support bound gives a compact test function. -/
theorem ball_compact (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) : HasCompactSupport f :=
  (isCompact_closedBall (0 : Space) ρ).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
    mem_closedBall_zero_iff.mpr (hf x hx)

omit [AddCommGroup V] [Module ℂ V] in
/-- The one-field kernel is continuous on the real slice. -/
theorem single_cont (d : Data T W) (l : Fin k → V) (r : Fin m → V) (P : V)
    (hz : z ∈ tubeP k) (hw : w ∈ tubeP m) {ε : ℝ} (he : 0 < ε) :
    Continuous (fun x => single W l r P z w ε (toOld x)) :=
  (d.diff _ (middle l P r)).continuousOn.comp_continuous
    ((pt_cont z w ε).comp toOld.continuous) fun x => pt_mem hz hw he (toOld x)

omit [AddCommGroup V] [Module ℂ V] in
/-- The two-field kernel is jointly continuous on the real slice. -/
theorem pair_cont (d : Data T W) (l : Fin k → V) (r : Fin m → V) (P Q : V)
    (hz : z ∈ tubeP k) (hw : w ∈ tubeP m) {ε : ℝ} (he : 0 < ε) :
    Continuous (Function.uncurry fun x y => pair W l r P Q z w ε (toOld x) (toOld y)) := by
  have c : Continuous (fun q : Space × Space => Wedge.pt2 z w ε (toOld q.1) (toOld q.2)) :=
    Wedge.pt2_cont.comp (by fun_prop : Continuous fun q : Space × Space => (ε, (toOld q.1, toOld q.2)))
  exact (d.diff _ (middle l P (Fin.cons Q r))).continuousOn.comp_continuous c
    fun q => Wedge.pt2_tube hz hw he _ _

/-- Change real coordinates in the double integral. -/
theorem change_pair (h f : Test) (K : GoT.E4 → GoT.E4 → ℂ) :
    (∫ x, ∫ y, pull h x * pull f y * K x y) = ∫ x, ∫ y, h x * f y * K (toOld x) (toOld y) := by
  rw [← integral_toOld]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [← integral_toOld]
  simp only [pull_toOld]

/-- Change real coordinates in the single integral. -/
theorem change_single (f : Test) (K : GoT.E4 → ℂ) :
    (∫ y, pull f y * K y) = ∫ y, f y * K (toOld y) := by
  rw [← integral_toOld]
  simp only [pull_toOld]

/-- The three regularized donor matrix elements with aligned exterior points. -/
def residual (W : Family V) (l : Fin k → V) (r : Fin m → V) (J P Q B : V)
    (z : Z k) (w : Z m) (h f : Test) (ε : ℝ) : ℂ :=
  (∫ x, ∫ y, pull h x * pull f y * pair W l r J P z (upAll ε w) ε x y) -
  (∫ y, ∫ x, pull f y * pull h x * pair W l r Q J (upAll ε z) w ε y x) -
  (∫ y, pull f y * single W l r B (upAll ε z) (upAll ε w) ε y)

/-- The jump estimate on the compact image of the spacing interval and the test support. -/
theorem residual_lim (d : Data T W) (hj : Jump o T J D)
    (ht : 0 ≤ τ) (hp : 0 ≤ ρ) (hr : τ + 2 * ρ < R)
    (pr : IsProfile τ R h) (hf : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ)
    (l : Fin k → V) (r : Fin m → V) (v : V) (hz : z ∈ tubeP k) (hw : w ∈ tubeP m) :
    Tendsto (residual W l r J v (o.par v) (D v) z w h f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t,b,ts,it,b1,kb,e⟩ := pr
  obtain ⟨dt,db⟩ := profile_smooth it b1 e
  have ch := profile_compact (time_compact ts) kb e
  have cf := ball_compact hf
  let K := (fun p : ℝ × Space => center z w p.1 p.2) '' (Set.Icc 0 1 ×ˢ tsupport f)
  have ck : IsCompact K := (isCompact_Icc.prod cf).image (center_cont z w)
  have sub : K ⊆ Paper.tube (k+(m+1)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact center_mem hz hw hp.1.1 p.2
  have real : ∀ p ∈ K, ∃ y : Space, ‖y‖ ≤ ρ ∧ p (slot k m) = fun μ => (y μ : ℂ) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.2,hf _ hp.2,center_real _ _ _ _⟩
  obtain ⟨C,δ,hδ,bound⟩ := hj τ ρ R b ht hp hr db kb b1 _ (slot k m) (middle l v r) K ck sub real
  have lim : Tendsto (fun ε : ℝ => (∫ y, ‖f y‖) * ((∫ s, ‖(t s : ℂ)‖) * (C * ε)))
      (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (u.const_mul C
      |>.const_mul (∫ s, ‖(t s : ℂ)‖) |>.const_mul (∫ y, ‖f y‖))
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ),
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε he hd h1
  have pos : 0 < ε := he
  have sz := shift_pos hz pos.le
  have sw := shift_pos hw pos.le
  rw [residual, change_pair, change_pair, change_single]
  refine double_bound ch cf dt.continuous ts it db.continuous kb e
    (pair_cont d l r J v hz sw pos) (pair_cont d l r (o.par v) J sz hw pos)
    (single_cont d l r (D v) sz sw pos) ?_
  intro y hy s hs
  have mem : center z w ε y ∈ K := ⟨(ε,y),⟨⟨pos.le,le_of_lt h1⟩,hy⟩,rfl⟩
  have bnd := bound ε pos hd _ mem s hs
  simp only [match_left d l r J v hz hw pos, match_right d l r J v hz hw pos,
    at_slot, update_slot, match_single d l r (D v) hz hw pos] at bnd
  exact bnd

end
end TargetReconstruction.Flux.Smear
