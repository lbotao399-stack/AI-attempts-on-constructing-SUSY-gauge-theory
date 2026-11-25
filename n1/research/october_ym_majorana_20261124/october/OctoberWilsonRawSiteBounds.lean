-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Profiles
import YM.Dash.Regular
import YM.Extraction.Inherited

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open Function Set Filter Metric YM YM.Lattice YM.Extraction YM.Extraction.Lease YM.FullVolume
open scoped Topology BigOperators
variable {G : Gauge} {C : Family G} {n : ℕ}

/-- The physical gap on a separated compact supplies one spatial Lipschitz constant
    for all sufficiently large periods and mesh cutoffs. -/
theorem raw_lattice_lipschitz (h : FixedBounds C) (v : Fin n → C.book.Token)
    (l : List (MotionIndex n)) {K : Set (Points n)} (hk : IsCompact K) (hK : K ⊆ conf n) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ᶠ p : ℕ in atTop, ∀ N ≥ N₀,
      ∀ x y : Positions n, tag (C.S.a N) x ∈ K → dist (tag (C.S.a N) y) (tag (C.S.a N) x) ≤ r →
      dist (gKernel C v l N p y) (gKernel C v l N p x) ≤ B * dist (tag (C.S.a N) y) (tag (C.S.a N) x) := by
  obtain ⟨r,hr,hT⟩ := hk.exists_cthickening_subset_open (conf_open n) hK
  obtain ⟨d,hd,hD⟩ := Gaps.someGrows C.S hk.cthickening hT
  choose f hf hF using fun j : MotionIndex n => h.bounds n v (j::l) d hd
  obtain ⟨b,hb,hB⟩ := ((eventually_ge_atTop (0:ℝ)).and (eventually_all.mpr fun j => eventually_ge_atTop (f j))).exists
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_all.mpr hF)
  refine ⟨r,b*Fintype.card (MotionIndex n),hr,mul_nonneg hb (Nat.cast_nonneg _),N₀,?_⟩
  filter_upwards [hD] with p hp N hn x y hx hy
  have hN := hN₀ N hn
  let F := gKernel C v l N p
  refine stroll (C.S.a_pos _) F _ _ _ _ hb hy (fun u j hu => ?_)
  rw [dist_eq_norm,unique_units F (C.S.a_pos _) j u,norm_smul,Real.norm_of_nonneg (C.S.a_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (C.S.a_pos _).le
  apply le_trans _ (hB j)
  apply hN j p u
  exact fun i k hik => Gaps.gridSeparation C.S _ rfl
    (hp _ (mem_cthickening_of_dist_le _ _ _ _ hx hu)) _ _ hik.symm

/-- Uniform spatial continuity of the full-cutoff rows as the physical period grows. -/
theorem raw_rows_oscillate (h : FixedBounds C) (v : Fin n → C.book.Token)
    {f : ℕ → Points n → ℂ}
    (hc : ∀ p, Cluster C .full p n (fun N => lifted C N p v) (f p)) : oscillation (conf n) f := by
  intro K hK hk ε hε
  obtain ⟨T,hT,hKT,hTConf⟩ := exists_compact_between hk (conf_open n) hK
  obtain ⟨r,B,hr,hB,N₀,hlip⟩ := raw_lattice_lipschitz h v [] hT hTConf
  let δ := min r (ε / (B+1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hlip, room C.S hk] with p hp hroom x hx y hy hxy
  let q (x : Points n) (N : ℕ) := address (C.S.a N) x
  have toward (x : Points n) : Tendsto (fun N => tag (C.S.a N) (q x N)) atTop (𝓝 x) := chosen x
  have row (x : Points n) (hx : x ∈ K) : Tendsto (fun N => lifted C N p v (q x N)) atTop (𝓝 (f p x)) :=
    (hc p).2 x ((no_wrap_hit C.S (hroom hx)).2 (hK hx)) (q x) id tendsto_id (toward x)
  have he : dist (f p x) (f p y) ≤ B * dist x y := by
    apply le_of_tendsto_of_tendsto ((row x hx).dist (row y hy)) (((toward x).dist (toward y)).const_mul B)
    filter_upwards [eventually_ge_atTop N₀, (toward y).eventually (mem_interior_iff_mem_nhds.mp (hKT hy)),
      ((toward x).dist (toward y)).eventually (gt_mem_nhds (hxy.trans_le (min_le_left ..)))] with N hN hY hXY
    exact hp N hN _ _ hY hXY.le
  apply he.trans_lt
  have hs := (lt_div_iff₀ (show 0 < B+1 by linarith)).mp (hxy.trans_le (min_le_right ..))
  nlinarith [dist_nonneg (x:=x) (y:=y)]

/-- Identify a full-cutoff smooth row with its extracted generic-point table, and
    extend its outer limit to every separated compact using the spatial bounds. -/
theorem raw_rows_meet (h : FixedBounds C) (v : Fin n → C.book.Token)
    {f : ℕ → Points n → ℂ} (hc : ∀ p, Cluster C .full p n (fun N => lifted C N p v) (f p))
    {o : Extraction.Order} {S : Table C.book} (hlim : o.PointLimits C S) (hs : S.Smooth) :
    Meets (conf n) (fun i => f (o.per i)) (fun x => S.read x v) := by
  obtain ⟨P,hm,hv⟩ := hlim
  have same (p : ℕ) (x : Points n) (hx : x ∈ Cyclic C.S p n) : f p x = (P p).read x v := by
    let q i := address (C.S.a (o.mesh i)) x
    have ht := (chosen (S:=C.S) x).comp o.mesh.cofinal
    exact tendsto_nhds_unique ((hc p).2 x (fun i j hij => ⟨timeAxis,hx i j hij timeAxis⟩) q _ o.mesh.cofinal ht)
      (o.evaluated C hm p n v x hx q ht)
  have limit (x : Points n) (hx : x ∈ generic n) : Tendsto (fun i => f (o.per i) x) atTop (𝓝 (S.read x v)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [o.per.cofinal.eventually (room C.S (isCompact_singleton (x:=x))),
      hv n {x} isCompact_singleton (singleton_subset_iff.mpr hx) v ε hε] with i hI hV
    rw [same _ x ((no_wrap_tie C.S (hI (mem_singleton x))).2 hx),dist_eq_norm]
    exact hV x (mem_singleton x)
  obtain ⟨w,hw⟩ := growFrom (conf_open n) (osc_pull (raw_rows_oscillate h v hc) o.per) (generic n)
    (Dash.full n) (fun x hx => (limit x hx.1).cauchySeq)
  have he : EqOn w (fun x => S.read x v) (conf n) := by
    apply YM.Extraction.Order.equal hw.continuousOn (S.smooth_read hs v).continuousOn
    intro x hx
    apply tendsto_nhds_unique _ (limit x hx)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hw.uniform {x} (singleton_subset_iff.mpr (generic_conf n hx)) isCompact_singleton ε hε).mono
      fun _ hi => hi x (mem_singleton x)
  refine ⟨(S.smooth_read hs v).continuousOn,fun K hK hk ε hε => ?_⟩
  filter_upwards [hw.uniform K hK hk ε hε] with i hi x hx
  rw [← (show w x = S.read x v from he (hK hx))]
  exact hi x hx

/-- Full-cutoff positional convergence is uniform over every raw grid site
    whose physical tag lies in a fixed compact, including compact sets crossing a seam. -/
theorem raw_grid_uniform {p : ℕ} {F : ℕ → Positions n → ℂ} {f : Points n → ℂ}
    (hc : Cluster C .full p n F f) {K : Set (Points n)} (hk : IsCompact K)
    (hK : K ⊆ NoHit C.S p n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ q : Positions n, tag (C.S.a N) q ∈ K →
      dist (F N q) (f (tag (C.S.a N) q)) < ε := by
  by_contra! bad
  choose s hs q hq hbad using frequently_atTop.mp bad
  obtain ⟨x,hx,u,hu,hU⟩ := hk.tendsto_subseq hq
  have hsu : Tendsto (s ∘ u) atTop atTop := tendsto_atTop_mono (fun i => hs (u i)) hu.tendsto_atTop
  have raw := hc.2 x (hK hx) (fun i => q (u i)) (s ∘ u) hsu hU
  have continuous := ((hc.1.continuousAt ((nohitOpen C.S p n).mem_nhds (hK hx))).tendsto).comp hU
  have H := raw.dist continuous
  rw [dist_self] at H
  obtain ⟨i,hi⟩ := (H.eventually (gt_mem_nhds hε)).exists
  exact (hbad (u i)).not_gt hi

end OctoberRecovery
#print axioms OctoberRecovery.raw_lattice_lipschitz
#print axioms OctoberRecovery.raw_rows_oscillate
#print axioms OctoberRecovery.raw_rows_meet
#print axioms OctoberRecovery.raw_grid_uniform
