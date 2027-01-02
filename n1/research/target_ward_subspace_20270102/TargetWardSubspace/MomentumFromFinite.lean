import TargetWardSubspace.Common

/-!
# Row 16 (`momentum`): finite-cutoff-to-period-to-continuum transfer into `MomentumOn W M`

Reduces `TargetReconstruction.MomentumOn W M` (the exact type of `LimitData.momentum`) to
finite-cutoff lattice translation Ward identities (with discrete forward difference quotients
on both `χ` and `f`, and explicit vanishing breaking/defect terms) **strictly beside words of `M`**.

Includes:
1. `momentumDefectAtOnM_of_finite`: finite-cutoff discrete difference-quotient identity →
   continuum-test period-`d` bound, using `differenceLimit` and `slotNode`.
2. `momentumAtOnM_of_beside`: explicit lattice stress-tensor `T n` (`StressReadOnM`) +
   discrete divergence breaking vanishing → exact `MomentumAtOnM` at period `d`.
3. `momentumOn_of_periods`: period-level `MomentumAtOnM` (with vanishing defect along `m → ∞`)
   → exact `MomentumOn W M` (no `WordLaws` required!).
4. `momentumOn_of_finite_subseq`: end-to-end finite-cutoff-to-continuum reduction along
   an optional further subsequence `t : ℕ → ℕ` of periods, strictly beside words of `M`.

**What remains open:** the finite-cutoff translation Ward defect estimate itself and the
existence/reading of the lattice stress tensor `Θ` beside words of `M`.
-/

namespace TargetWardSubspace
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Statements -/

/-- Period-`d` smeared translation Ward identity restricted strictly to words of `M`. -/
def MomentumAtOnM (d : ℝ) (S : Word V → ℂ) (M : Submodule ℂ V)
    (Θ : Fin 4 → Fin 4 → V) : Prop :=
  ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
    LabelsIn M (u ++ (v, f) :: u') → Separate d (u ++ (v, f) :: u') →
    HasCompactSupport χ → Central d χ →
    (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) →
    (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
    ∑ μ, S ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')) =
      S (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u')

/-- Reading a continuum stress-tensor label `Θ μ σ` from a lattice stress field `T n`,
restricted strictly to outside words with `LabelsIn M`. -/
def StressReadOnM (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+)
    (F : ∀ n, SiteFields o (N n)) (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V)
    (T : ∀ n, Fin 4 → Fin 4 → Lattice (N n) → GaugeField (N n * 2) → Grassmann (N n)) : Prop :=
  ∀ μ σ (w : Word V) (g : Test),
    LabelsIn M w → Separate d ((0, g) :: w) → Central d g →
    Tendsto (fun n => (F n).value d (β n) c ((Θ μ σ, g) :: w) -
      (F n).beside d (β n) c 4 w g (T n μ σ)) atTop (𝓝 0)

/-- Finite-cutoff lattice-field version with explicit stress-tensor field `T n`
and `quotientTest` on `χ` and `f`, restricted strictly to words of `M`. -/
def FiniteMomentumBreakingOnM (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (β : ℕ → ℝ) (N : ℕ → ℕ+)
    (F : ∀ n, SiteFields o (N n)) (M : Submodule ℂ V)
    (T : ∀ n, Fin 4 → Fin 4 → Lattice (N n) → GaugeField (N n * 2) → Grassmann (N n)) : Prop :=
  ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
    LabelsIn M (u ++ (v, f) :: u') → Separate d (u ++ (v, f) :: u') →
    HasCompactSupport χ → Central d χ →
    (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) →
    (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
    Tendsto (fun n =>
      (∑ μ, (F n).beside d (β n) c 4 (u ++ (v, f) :: u') (quotientTest χ (d / N n) μ) (T n μ σ)) -
        (F n).value d (β n) c (u ++ (v, quotientTest f (d / N n) σ) :: u')) atTop (𝓝 0)

/-! ## Support and CLM helpers -/

private theorem lineDeriv_disjoint_of_eventually_one {f χ : Test} (μ : Fin 4)
    (h1 : ∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) :
    Disjoint (tsupport (((∂_{(EuclideanSpace.single μ 1 : Space)} χ : Test) : Space → ℂ)))
      (tsupport f) := by
  let dχ : Test := ∂_{(EuclideanSpace.single μ 1 : Space)} χ
  refine Set.disjoint_right.mpr fun x hx hxd => ?_
  have hev : ∀ᶠ y in 𝓝 x, dχ y = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr (h1 x hx)] with y hy
    have hd0 : HasFDerivAt (χ : Space → ℂ) (0 : Space →L[ℝ] ℂ) y :=
      (hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq hy
    have hld : dχ y = (fderiv ℝ (χ : Space → ℂ) y) (EuclideanSpace.single μ 1) := by
      simp only [dχ, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hld, hd0.fderiv, _root_.zero_apply]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hxd

private theorem central_gap {d : ℝ} {h : Test} (hh : HasCompactSupport h) (hc : Central d h) :
    ∃ η > 0, ∀ x ∈ tsupport h, ∀ μ, |x μ| ≤ d / 2 - η := by
  have ho : IsOpen {x : Space | ∀ μ, |x μ| < d / 2} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun μ => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r, hr, hsub⟩ := hh.exists_cthickening_subset_open ho (fun x hx => hc x hx)
  refine ⟨r / 2, half_pos hr, fun x hx μ => ?_⟩
  have hr2 : 0 < r / 2 := half_pos hr
  have hmem_pos : x + (r / 2) • EuclideanSpace.single μ 1 ∈ Metric.cthickening r (tsupport h) :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ hx (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg hr2.le]; linarith)
  have hmem_neg : x - (r / 2) • EuclideanSpace.single μ 1 ∈ Metric.cthickening r (tsupport h) :=
    Metric.mem_cthickening_of_dist_le _ _ _ _ hx (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, PiLp.norm_single, norm_one,
        mul_one, Real.norm_of_nonneg hr2.le]; linarith)
  have h1 := hsub hmem_pos μ
  have h2 := hsub hmem_neg μ
  have hsng : (EuclideanSpace.single μ (1 : ℝ) : Space) μ = 1 := by
    simp [EuclideanSpace.single]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hsng, smul_eq_mul, mul_one] at h1 h2
  rw [abs_le]
  exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h1).2]⟩

omit [AddCommGroup V] [Module ℂ V] in
private theorem separate_cons_front_of_central {d : ℝ} {w : Word V} {v : V} {g : Test}
    (hw : Separate d w) (hg : HasCompactSupport g) (hgc : Central d g)
    (hwc : ∀ e ∈ w, Central d e.2)
    (hdisj : ∀ e ∈ w, Disjoint (tsupport g) (tsupport e.2)) :
    Separate d ((v, g) :: w) := by
  obtain ⟨ε0, hε0, hcomp, hpair⟩ := hw
  have hmargin : ∀ (e : V × Test), e ∈ w →
      ∃ εe > 0, ∀ x ∈ tsupport g, ∀ y ∈ tsupport e.2,
        ∀ n : Fin 4 → ℤ, εe ≤ ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖ := by
    intro e he
    have hBe : IsCompact (tsupport e.2) := hcomp e he
    have h0 : ∃ δ0 > 0, ∀ x ∈ tsupport g, ∀ y ∈ tsupport e.2, δ0 ≤ ‖x - y‖ := by
      by_cases hne : (tsupport g).Nonempty ∧ (tsupport e.2).Nonempty
      · obtain ⟨x0, hx0, hmin⟩ := hg.exists_isMinOn hne.1
          (Metric.continuous_infDist_pt (tsupport e.2)).continuousOn
        have hpos : 0 < Metric.infDist x0 (tsupport e.2) :=
          (hBe.isClosed.notMem_iff_infDist_pos hne.2).mp
            (Set.disjoint_left.mp (hdisj e he) hx0)
        refine ⟨Metric.infDist x0 (tsupport e.2), hpos, fun x hx y hy => ?_⟩
        calc Metric.infDist x0 (tsupport e.2)
            ≤ Metric.infDist x (tsupport e.2) := hmin hx
          _ ≤ dist x y := Metric.infDist_le_dist_of_mem hy
          _ = ‖x - y‖ := dist_eq_norm x y
      · exact ⟨1, one_pos, fun x hx y hy => absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hne⟩
    obtain ⟨δ0, hδ0, h0⟩ := h0
    obtain ⟨η1, hη1, h1⟩ := central_gap hg hgc
    obtain ⟨η2, hη2, h2⟩ := central_gap hBe (hwc e he)
    refine ⟨min δ0 (η1 + η2), lt_min hδ0 (by linarith), fun x hx y hy n => ?_⟩
    by_cases hn : n = 0
    · subst hn
      have hz : (WithLp.toLp 2 fun _ : Fin 4 => (0 : ℝ) : Space) = 0 := rfl
      simp only [Pi.zero_apply, Int.cast_zero, hz, smul_zero, sub_zero]
      exact (min_le_left δ0 (η1 + η2)).trans (h0 x hx y hy)
    · have hex : ∃ μ : Fin 4, n μ ≠ 0 := by
        by_contra hall; push Not at hall; exact hn (funext hall)
      obtain ⟨μ, hμ⟩ := hex
      have hn1 : (1 : ℝ) ≤ |(n μ : ℝ)| := by exact_mod_cast Int.one_le_abs hμ
      have hd_pos : 0 < d := by linarith [h1 x hx μ, abs_nonneg (x μ)]
      have hdn : d ≤ |d * (n μ : ℝ)| := by rw [abs_mul, abs_of_pos hd_pos]; nlinarith
      have hxy : |x μ - y μ| ≤ d - (η1 + η2) := by
        calc |x μ - y μ| ≤ |x μ| + |y μ| := abs_sub _ _
          _ ≤ (d / 2 - η1) + (d / 2 - η2) := add_le_add (h1 x hx μ) (h2 y hy μ)
          _ = d - (η1 + η2) := by ring
      have htri : |d * (n μ : ℝ)| - |x μ - y μ| ≤ |(x μ - y μ) - d * (n μ : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (d * (n μ : ℝ)) (x μ - y μ)
        rw [abs_sub_comm (d * (n μ : ℝ)) (x μ - y μ)] at this; linarith
      have hnorm : |(x μ - y μ) - d * (n μ : ℝ)| ≤
          ‖x - y - d • (WithLp.toLp 2 fun ν => (n ν : ℝ) : Space)‖ := by
        have heval : (x - y - d • (WithLp.toLp 2 fun ν => (n ν : ℝ) : Space)) μ =
            (x μ - y μ) - d * (n μ : ℝ) := by simp
        rw [← heval, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ μ
      linarith [min_le_right δ0 (η1 + η2)]
  have hhead : ∃ ε1 > 0, ∀ e ∈ w, ∀ x ∈ tsupport g, ∀ y ∈ tsupport e.2,
      ∀ n : Fin 4 → ℤ, ε1 ≤ ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖ := by
    have hrec : ∀ (l : Word V), (∀ e ∈ l, ∃ εe > 0, ∀ x ∈ tsupport g, ∀ y ∈ tsupport e.2,
        ∀ n : Fin 4 → ℤ, εe ≤ ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖) →
        ∃ ε1 > 0, ∀ e ∈ l, ∀ x ∈ tsupport g, ∀ y ∈ tsupport e.2,
          ∀ n : Fin 4 → ℤ, ε1 ≤ ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖ := by
      intro l hl
      induction l with
      | nil => exact ⟨1, one_pos, fun _ h => by simp at h⟩
      | cons a l ih =>
        obtain ⟨εa, hεa, ha⟩ := hl a (by simp)
        obtain ⟨εl, hεl, hl'⟩ := ih (fun e he => hl e (by simp [he]))
        refine ⟨min εa εl, lt_min hεa hεl, fun e he x hx y hy n => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact (min_le_left εa εl).trans (ha x hx y hy n)
        · exact (min_le_right εa εl).trans (hl' e he' x hx y hy n)
    exact hrec w hmargin
  obtain ⟨ε1, hε1, h1⟩ := hhead
  refine ⟨min ε0 ε1, lt_min hε0 hε1, fun e he => ?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
  · rcases List.mem_cons.mp he with rfl | he'
    · exact hg
    · exact hcomp e he'
  · intro e he x hx y hy n
    exact (min_le_right ε0 ε1).trans (h1 e he x hx y hy n)
  · exact hpair.imp fun h x hx y hy n => (min_le_left ε0 ε1).trans (h x hx y hy n)

private theorem exists_slot_clm {o : Ops V} {N : ℕ+} (F : SiteFields o N) (d β : ℝ)
    (c : SU2 → ℝ) (hd : 0 < d) (hc : IsCutoff c) (u u' : Word V) (v : V) :
    ∃ L : Test →L[ℂ] ℂ, ∀ g : Test, L g = F.value d β c (u ++ (v, g) :: u') := by
  obtain ⟨E, hE, _⟩ := linearExpectation N β c hc
  let sMap (v' : V) (x : Lattice N) : Observables N := ⟨F.φ v' x, F.tame v' x⟩
  have hobs (g : Test) :
      F.observable d v g = ∑ x : Lattice N, ((d / N : ℝ) : ℂ)^4 •
        (wrapped d true g (position (d / N) x) • sMap v x +
         wrapped d false g (position (d / N) x) • sMap (o.par v) x) := by
    apply Subtype.ext
    change F.smeared d v g = (Observables N).val _
    rw [map_sum]
    funext U
    rw [Finset.sum_apply]
    rfl
  let φ : Test →ₗ[ℂ] ℂ :=
    { toFun := fun g => F.value d β c (u ++ (v, g) :: u')
      map_add' := fun g1 g2 => by
        rw [F.value_eq d β c E hE, F.value_eq d β c E hE, F.value_eq d β c E hE]
        have hlin : F.observable d v (g1 + g2) = F.observable d v g1 + F.observable d v g2 := by
          simp only [hobs, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have h1 := (wrappedLinear d true (position (d / N) x) hd).1 g1 g2
          have h2 := (wrappedLinear d false (position (d / N) x) hd).1 g1 g2
          rw [h1, h2, add_smul, add_smul, ← smul_add]
          congr 1; abel
        simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
          hlin, mul_add, add_mul, map_add]
      map_smul' := fun r g => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [F.value_eq d β c E hE, F.value_eq d β c E hE]
        have hlin : F.observable d v (r • g) = r • F.observable d v g := by
          simp only [hobs, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have h1 := (wrappedLinear d true (position (d / N) x) hd).2 r g
          have h2 := (wrappedLinear d false (position (d / N) x) hd).2 r g
          rw [h1, h2, mul_smul, mul_smul, ← smul_add, smul_comm]
        simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
          hlin, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] }
  have hcb : Continuous φ := by
    let pL := (u.map fun e => F.observable d e.1 e.2).prod
    let pR := (u'.map fun e => F.observable d e.1 e.2).prod
    have hfun : (φ : Test → ℂ) = fun g => E (pL * F.observable d v g * pR) := by
      funext g
      change F.value d β c (u ++ (v, g) :: u') = _
      rw [F.value_eq d β c E hE]
      simp [pL, pR, List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
    rw [hfun]
    simp only [hobs, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, map_sum, map_smul, map_add, smul_eq_mul]
    refine continuous_finsetSum Finset.univ fun x _ => Continuous.add ?_ ?_
    · exact continuous_const.mul ((wrappedContinuous d true (position (d / N) x) hd).mul continuous_const)
    · exact continuous_const.mul ((wrappedContinuous d false (position (d / N) x) hd).mul continuous_const)
  exact ⟨⟨φ, hcb⟩, fun _ => rfl⟩

private theorem f_support_room {d : ℝ} {u u' : Word V} {v : V} {f : Test}
    (hw : Separate d (u ++ (v, f) :: u')) (hfc : Central d f) :
    ∃ Kf : Set Space, IsCompact Kf ∧ tsupport f ⊆ interior Kf ∧
      ∀ g : Test, tsupport g ⊆ Kf → Separate d (u ++ (v, g) :: u') := by
  obtain ⟨δf, _, hk, hi, htest⟩ := Ward.supportRoom (separate_move_middle_end (v' := 0) hw) hfc
  exact ⟨Metric.cthickening δf (tsupport f), hk, hi,
    fun g hg => separate_move_end_middle (v' := v) ((htest g hg).2 v)⟩

omit [AddCommGroup V] [Module ℂ V] in
private theorem shell_compact_set {d : ℝ} (hd : 0 < d) {N : ℕ → ℕ+} {u u' : Word V} {v : V} {f χ : Test}
    (hw : Separate d (u ++ (v, f) :: u')) (hwcent : ∀ e ∈ u ++ (v, f) :: u', Central d e.2)
    (hχc : HasCompactSupport χ) (hχcent : Central d χ)
    (h1 : ∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1)
    (hdisj : ∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2))
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop) (μ : Fin 4) :
    ∃ K : Set Space, IsCompact K ∧
      (∀ᶠ n in atTop, tsupport (quotientTest χ (d / N n) μ) ⊆ K) ∧
      tsupport (((∂_{(EuclideanSpace.single μ 1 : Space)} χ : Test) : Space → ℂ)) ⊆ K ∧
      (∀ g : Test, tsupport g ⊆ K →
        Central d g ∧ ∀ θ : V, Separate d ((θ, g) :: (u ++ (v, f) :: u'))) := by
  have hf_comp : IsCompact (tsupport f) := by
    obtain ⟨_, _, hc', _⟩ := hw; exact hc' (v, f) (by simp)
  have hopen1 : IsOpen {x : Space | ∀ᶠ x' in 𝓝 x, χ x' = 1} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  obtain ⟨r1, hr1, hsub1⟩ := hf_comp.exists_cthickening_subset_open hopen1 (fun x hx => h1 x hx)
  have ho_cell : IsOpen {x : Space | ∀ ν, |x ν| < d / 2} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun ν => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r_cell, hr_cell, hsub_cell⟩ := IsCompact.exists_cthickening_subset_open hχc ho_cell hχcent
  have hmem_disj : ∃ r_d > 0, ∀ e ∈ u ++ u',
      Metric.cthickening r_d (tsupport χ) ⊆ (tsupport e.2)ᶜ := by
    have hrec : ∀ (l : Word V), (∀ e ∈ l, Disjoint (tsupport χ) (tsupport e.2)) →
        ∃ r > 0, ∀ e ∈ l, Metric.cthickening r (tsupport χ) ⊆ (tsupport e.2)ᶜ := by
      intro l hl
      induction l with
      | nil => exact ⟨1, one_pos, fun _ h => by simp at h⟩
      | cons e l ih =>
        obtain ⟨ra, hra, ha⟩ := ih (fun a ha => hl a (by simp [ha]))
        obtain ⟨rb, hrb, hb⟩ := IsCompact.exists_cthickening_subset_open hχc (isClosed_tsupport e.2).isOpen_compl
          (fun x hx => Set.disjoint_left.mp (hl e (by simp)) hx)
        refine ⟨min ra rb, lt_min hra hrb, fun a ha' => ?_⟩
        rcases List.mem_cons.mp ha' with rfl | hrest
        · exact (Metric.cthickening_mono (min_le_right _ _) _).trans hb
        · exact (Metric.cthickening_mono (min_le_left _ _) _).trans (ha a hrest)
    exact hrec (u ++ u') hdisj
  obtain ⟨r_d, hr_d, hsub_d⟩ := hmem_disj
  let r := min (min r_cell r_d) (r1 / 2)
  have hr : 0 < r := lt_min (lt_min hr_cell hr_d) (half_pos hr1)
  let K : Set Space := Metric.cthickening r (tsupport χ) \ Metric.thickening (r1 / 2) (tsupport f)
  have hK_comp : IsCompact K :=
    (IsCompact.cthickening hχc).of_isClosed_subset
      (Metric.isClosed_cthickening.sdiff Metric.isOpen_thickening) Set.sdiff_subset
  refine ⟨K, hK_comp, ?_, ?_, ?_⟩
  · have hstep : Tendsto (fun n => ‖(d / N n) • (EuclideanSpace.single μ 1 : Space)‖) atTop (𝓝 0) := by
      have _ := hd
      simpa [zero_smul] using ((hN.const_div_atTop d).smul
        (tendsto_const_nhds (x := (EuclideanSpace.single μ 1 : Space)))).norm
    filter_upwards [hstep.eventually (gt_mem_nhds hr)] with n hn
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx => ?_) hK_comp.isClosed
    rw [quotientTest_spec χ (d / N n) μ x]
    by_cases hthick : x ∈ Metric.thickening (r1 / 2) (tsupport f)
    · have h1m : x ∈ Metric.cthickening r1 (tsupport f) :=
        Metric.cthickening_mono (by linarith) _ (Metric.thickening_subset_cthickening _ _ hthick)
      have hx1 : χ x = 1 := (hsub1 h1m).self_of_nhds
      have hxn_mem : x + (d / N n) • EuclideanSpace.single μ 1 ∈ Metric.cthickening r1 (tsupport f) := by
        obtain ⟨z, hz, hdist⟩ := Metric.mem_thickening_iff.mp hthick
        refine Metric.mem_cthickening_of_dist_le _ _ _ _ hz ?_
        calc dist (x + (d / N n) • EuclideanSpace.single μ 1) z
            ≤ dist (x + (d / N n) • EuclideanSpace.single μ 1) x + dist x z := dist_triangle _ _ _
          _ = ‖(d / N n) • (EuclideanSpace.single μ 1 : Space)‖ + dist x z := by simp [dist_eq_norm]
          _ ≤ r + r1 / 2 := add_le_add hn.le hdist.le
          _ ≤ r1 / 2 + r1 / 2 := by linarith [min_le_right (min r_cell r_d) (r1 / 2)]
          _ = r1 := by ring
      rw [(hsub1 hxn_mem).self_of_nhds, hx1, sub_self, mul_zero]
    · have hnot : x ∉ Metric.cthickening r (tsupport χ) := fun hc' => hx ⟨hc', hthick⟩
      have h1z : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hnot (Metric.mem_cthickening_of_dist_le _ _ _ _ h (by simp [hr.le]))
      have h2z : χ (x + (d / N n) • EuclideanSpace.single μ 1) = 0 := by
        apply image_eq_zero_of_notMem_tsupport; intro h; apply hnot
        refine Metric.mem_cthickening_of_dist_le _ _ _ _ h ?_
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hn.le
      rw [h2z, h1z, sub_zero, mul_zero]
  · let dχ : Test := ∂_{(EuclideanSpace.single μ 1 : Space)} χ
    intro x hx
    refine ⟨Metric.mem_cthickening_of_dist_le _ _ _ _
      (SchwartzMap.tsupport_lineDerivOp_subset _ _ hx) (by simp [hr.le]), fun hthick => ?_⟩
    have hmem : ∀ᶠ x' in 𝓝 x, χ x' = 1 :=
      hsub1 (Metric.cthickening_mono (by linarith) _ (Metric.thickening_subset_cthickening _ _ hthick))
    have hev : ∀ᶠ y in 𝓝 x, dχ y = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hmem] with y hy
      have hdy : HasFDerivAt (χ : Space → ℂ) (0 : Space →L[ℝ] ℂ) y :=
        (hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq hy
      have hld : dχ y = (fderiv ℝ (χ : Space → ℂ) y) (EuclideanSpace.single μ 1) := by
        simp only [dχ, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [hld, hdy.fderiv, _root_.zero_apply]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx
  · intro g hg
    have hgc : HasCompactSupport g := hK_comp.of_isClosed_subset (isClosed_tsupport _) hg
    have hgcent : Central d g := fun x hx =>
      hsub_cell (Metric.cthickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _ (hg hx).1)
    refine ⟨hgcent, fun θ => separate_cons_front_of_central hw hgc hgcent hwcent fun e he => ?_⟩
    rcases List.mem_append.mp he with hu | hrest
    · exact Set.disjoint_left.mpr fun x hx hxe =>
        hsub_d e (List.mem_append_left _ hu)
          (Metric.cthickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _ (hg hx).1) hxe
    · rcases List.mem_cons.mp hrest with rfl | hu'
      · exact Set.disjoint_left.mpr fun x hx hxf =>
          (hg hx).2 (Metric.self_subset_thickening (half_pos hr1) _ hxf)
      · exact Set.disjoint_left.mpr fun x hx hxe =>
          hsub_d e (List.mem_append_right _ hu')
            (Metric.cthickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _ (hg hx).1) hxe

/-! ## Step 1: Finite cutoff to fixed period `d` -/

/-- **Row 16, Step 1 (finite cutoffs → period `d`, with explicit defect bound):**
from a finite-cutoff discrete difference-quotient translation Ward identity (with defect
bounded by `δ`) on `M`, `differenceLimit` and `slotNode` yield the continuum-test period-`d` bound. -/
theorem momentumDefectAtOnM_of_finite
    (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℝ) (N : ℕ → ℕ+)
    (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ) (Θ : Fin 4 → Fin 4 → V)
    (hd : 0 < d) (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hcut : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w)))
    (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4) (δ : ℝ)
    (hw : Separate d (u ++ (v, f) :: u'))
    (hwcent : ∀ e ∈ u ++ (v, f) :: u', Central d e.2)
    (hχc : HasCompactSupport χ) (hχcent : Central d χ)
    (h1 : ∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1)
    (hdisj : ∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2))
    (hfin : ∀ᶠ n in atTop,
      ‖(∑ μ, (F n).value d (β n) c ((Θ μ σ, quotientTest χ (d / N n) μ) :: (u ++ (v, f) :: u'))) -
        (F n).value d (β n) c (u ++ (v, quotientTest f (d / N n) σ) :: u')‖ ≤ δ) :
    ‖(∑ μ, S ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u'))) -
      S (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u')‖ ≤ δ := by
  obtain ⟨Kf, hKf, hif, htf⟩ := f_support_room hw (hwcent (v, f) (by simp))
  choose Lf hLf using fun n => exists_slot_clm (F n) d (β n) c hd hc u u' v
  have hf_lim : Tendsto (fun n => (F n).value d (β n) c (u ++ (v, quotientTest f (d / N n) σ) :: u'))
      atTop (𝓝 (S (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u'))) := by
    have hLK : ∀ g : Test, tsupport g ⊆ Kf →
        Tendsto (fun n => Lf n g) atTop (𝓝 (S (u ++ (v, g) :: u'))) :=
      fun g hg => by simpa only [hLf] using hcut _ (htf g hg)
    simpa only [hLf] using quotient_limit Lf (fun g => S (u ++ (v, g) :: u')) Kf f σ
      (fun n => d / N n) hKf hif hLK
      (fun n => div_pos hd (by exact_mod_cast (N n).pos)) (hN.const_div_atTop d)
  have hχ_lim (μ : Fin 4) :
      Tendsto (fun n => (F n).value d (β n) c
        ((Θ μ σ, quotientTest χ (d / N n) μ) :: (u ++ (v, f) :: u')))
        atTop (𝓝 (S ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')))) := by
    obtain ⟨K, hK_comp, hq_supp, hd_supp, hK_sep⟩ :=
      shell_compact_set hd hw hwcent hχc hχcent h1 hdisj hN μ
    choose Lχ hLχ using fun n =>
      (by simpa using exists_slot_clm (F n) d (β n) c hd hc [] (u ++ (v, f) :: u') (Θ μ σ) :
        ∃ L : Test →L[ℂ] ℂ, ∀ g : Test, L g = (F n).value d (β n) c ((Θ μ σ, g) :: (u ++ (v, f) :: u')))
    have hconv := slotNode K hK_comp.isClosed Lχ
      (fun g hg => ⟨S ((Θ μ σ, g) :: (u ++ (v, f) :: u')),
        by simpa only [hLχ, List.nil_append] using hcut _ ((hK_sep g hg).2 (Θ μ σ))⟩)
      (fun n => quotientTest χ (d / N n) μ)
      (∂_{(EuclideanSpace.single μ 1 : Space)} χ)
      hq_supp hd_supp
      (DifferenceProof.tendsto
        (fun n => div_pos hd (by exact_mod_cast (N n).pos))
        (hN.const_div_atTop d)
        (fun n => quotientTest_spec χ (d / N n) μ))
    have hbase : Tendsto (fun n => Lχ n (∂_{(EuclideanSpace.single μ 1 : Space)} χ))
        atTop (𝓝 (S ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')))) := by
      simpa only [hLχ, List.nil_append] using hcut _ ((hK_sep _ hd_supp).2 (Θ μ σ))
    simpa only [hLχ, List.nil_append, sub_add_cancel, zero_add] using hconv.add hbase
  exact le_of_tendsto ((tendsto_finsetSum Finset.univ fun μ _ => hχ_lim μ).sub hf_lim).norm hfin

/-- **Row 16, Step 1 (explicit lattice stress tensor `T n`):**
from `StressReadOnM` and `FiniteMomentumBreakingOnM` (discrete difference quotients on
both `χ` and `f`), deduce exact `MomentumAtOnM` at period `d`. -/
theorem momentumAtOnM_of_beside
    (o : Ops V) (d : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℝ) (N : ℕ → ℕ+)
    (F : ∀ n, SiteFields o (N n)) (S : Word V → ℂ) (M : Submodule ℂ V)
    (Θ : Fin 4 → Fin 4 → V)
    (T : ∀ n, Fin 4 → Fin 4 → Lattice (N n) → GaugeField (N n * 2) → Grassmann (N n))
    (hd : 0 < d) (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hcut : ∀ w, Separate d w → Tendsto (fun n => (F n).value d (β n) c w) atTop (𝓝 (S w)))
    (hread : StressReadOnM o d c β N F M Θ T)
    (hbreak : FiniteMomentumBreakingOnM o d c β N F M T) :
    ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
      LabelsIn M (u ++ (v, f) :: u') → Separate d (u ++ (v, f) :: u') →
      (∀ e ∈ u ++ (v, f) :: u', Central d e.2) →
      HasCompactSupport χ → Central d χ →
      (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) →
      (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
      ∑ μ, S ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')) =
        S (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u') := by
  intro u u' v f χ σ hM hw hwcent hχc hχcent h1 hdisj
  obtain ⟨Kf, hKf, hif, htf⟩ := f_support_room hw (hwcent (v, f) (by simp))
  choose Lf hLf using fun n => exists_slot_clm (F n) d (β n) c hd hc u u' v
  have hf_lim : Tendsto (fun n => (F n).value d (β n) c (u ++ (v, quotientTest f (d / N n) σ) :: u'))
      atTop (𝓝 (S (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u'))) := by
    have hLK : ∀ g : Test, tsupport g ⊆ Kf →
        Tendsto (fun n => Lf n g) atTop (𝓝 (S (u ++ (v, g) :: u'))) :=
      fun g hg => by simpa only [hLf] using hcut _ (htf g hg)
    simpa only [hLf] using quotient_limit Lf (fun g => S (u ++ (v, g) :: u')) Kf f σ
      (fun n => d / N n) hKf hif hLK
      (fun n => div_pos hd (by exact_mod_cast (N n).pos)) (hN.const_div_atTop d)
  have hχ_lim (μ : Fin 4) :
      Tendsto (fun n => (F n).beside d (β n) c 4 (u ++ (v, f) :: u')
        (quotientTest χ (d / N n) μ) (T n μ σ))
        atTop (𝓝 (S ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')))) := by
    obtain ⟨K, hK_comp, hq_supp, hd_supp, hK_sep⟩ :=
      shell_compact_set hd hw hwcent hχc hχcent h1 hdisj hN μ
    let L := fun n => insertion (F n) d (β n) c (u ++ (v, f) :: u') (T n μ σ)
    have hLK : ∀ g : Test, tsupport g ⊆ K →
        Tendsto (fun n => L n g) atTop (𝓝 (S ((Θ μ σ, g) :: (u ++ (v, f) :: u')))) := by
      intro g hg
      obtain ⟨hcg, hsg⟩ := hK_sep g hg
      have ht := (hcut _ (hsg (Θ μ σ))).sub (hread μ σ (u ++ (v, f) :: u') g hM (hsg 0) hcg)
      simp only [sub_zero, sub_sub_cancel] at ht
      simpa only [L, insertion_apply] using ht
    have hconv := slotNode K hK_comp.isClosed L
      (fun g hg => ⟨_, hLK g hg⟩)
      (fun n => quotientTest χ (d / N n) μ)
      (∂_{(EuclideanSpace.single μ 1 : Space)} χ)
      hq_supp hd_supp
      (DifferenceProof.tendsto
        (fun n => div_pos hd (by exact_mod_cast (N n).pos))
        (hN.const_div_atTop d)
        (fun n => quotientTest_spec χ (d / N n) μ))
    simpa only [L, insertion_apply, sub_add_cancel, zero_add] using hconv.add (hLK _ hd_supp)
  have htot := (tendsto_finsetSum Finset.univ fun μ _ => hχ_lim μ).sub hf_lim
  exact sub_eq_zero.mp (tendsto_nhds_unique htot (hbreak u u' v f χ σ hM hw hχc hχcent h1 hdisj))

/-! ## Step 2: Period-to-continuum transfer into `MomentumOn W M` -/

/-- **Row 16, Step 2 (periods → `MomentumOn W M`):**
no `WordLaws` needed — only `Tendsto (p ∘ t) atTop atTop`, `PeriodLimit`, and vanishing
period-level translation Ward defect beside words of `M`.
Exact type match with `TargetReconstruction.LimitData.momentum`. -/
theorem momentumOn_of_periods
    (S : ℕ → Word V → ℂ) (W : Word V → ℂ) (M : Submodule ℂ V)
    (Θ : Fin 4 → Fin 4 → V) (t : ℕ → ℕ) (ht : StrictMono t)
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hdef : ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
      LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
      HasCompactSupport χ →
      (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) →
      (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
      Tendsto (fun i =>
        (∑ μ, S (t i) ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u'))) -
          S (t i) (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u'))
        atTop (𝓝 0)) :
    MomentumOn W M := by
  refine ⟨Θ, fun u u' v f χ σ hM hw hχc h1 hdisj => ?_⟩
  have hLHS : Tendsto (fun i =>
      ∑ μ, S (t i) ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')))
      atTop (𝓝 (∑ μ, W ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')))) := by
    refine tendsto_finsetSum Finset.univ fun μ _ => ?_
    have hdμ : Disjoined ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u')) := by
      have hsub := SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ 1 : Space) χ
      refine disjoined_cons_front hw (hχc.of_isClosed_subset (isClosed_tsupport _) hsub) fun e he => ?_
      rcases List.mem_append.mp he with hu | hrest
      · exact (hdisj e (List.mem_append_left _ hu)).mono_left hsub
      · rcases List.mem_cons.mp hrest with rfl | hu'
        · exact lineDeriv_disjoint_of_eventually_one μ h1
        · exact (hdisj e (List.mem_append_right _ hu')).mono_left hsub
    exact (hlim _ hdμ).comp ht.tendsto_atTop
  have hRHS : Tendsto (fun i =>
      S (t i) (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u'))
      atTop (𝓝 (W (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u'))) :=
    (hlim _ (disjoined_update_test hw (SchwartzMap.tsupport_lineDerivOp_subset _ _))).comp ht.tendsto_atTop
  exact sub_eq_zero.mp (tendsto_nhds_unique (hLHS.sub hRHS) (hdef u u' v f χ σ hM hw hχc h1 hdisj))

/-- **Row 16, end-to-end (finite cutoffs → periods → `MomentumOn W M`):**
uses `momentumDefectAtOnM_of_finite` at each period along a subsequence `t` (with defect
bound `η i → 0`) and passes to `W`. Exact match to `TargetReconstruction.LimitData.momentum`. -/
theorem momentumOn_of_finite_subseq
    (o : Ops V) (p : ℕ → ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (F : ∀ m n, SiteFields o (N m n)) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (M : Submodule ℂ V) (Θ : Fin 4 → Fin 4 → V)
    (t : ℕ → ℕ) (ht : StrictMono t) (hp : Tendsto (p ∘ t) atTop atTop)
    (hpos : ∀ᶠ i in atTop, 0 < p (t i))
    (hN : ∀ᶠ i in atTop, Tendsto (fun n => (N (t i) n : ℝ)) atTop atTop)
    (hcut : ∀ m w, Separate (p m) w →
      Tendsto (fun n => (F m n).value (p m) (β m n) c w) atTop (𝓝 (S m w)))
    (hlim : ∀ w, Disjoined w → Tendsto (fun m => S m w) atTop (𝓝 (W w)))
    (hfin : ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
      LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') →
      HasCompactSupport χ →
      (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) →
      (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
      ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, ∀ᶠ n in atTop,
          ‖(∑ μ, (F (t i) n).value (p (t i)) (β (t i) n) c
              ((Θ μ σ, quotientTest χ (p (t i) / N (t i) n) μ) :: (u ++ (v, f) :: u'))) -
            (F (t i) n).value (p (t i)) (β (t i) n) c
              (u ++ (v, quotientTest f (p (t i) / N (t i) n) σ) :: u')‖ ≤ η i) :
    MomentumOn W M := by
  refine momentumOn_of_periods S W M Θ t ht hlim ?_
  intro u u' v f χ σ hM hw hχc h1 hdisj
  obtain ⟨η, hη, hb⟩ := hfin u u' v f χ σ hM hw hχc h1 hdisj
  have hχ_cent : ∀ᶠ i in atTop, Central (p (t i)) χ := by
    obtain ⟨C, hC⟩ := hχc.isBounded.exists_norm_le
    filter_upwards [hp.eventually_gt_atTop (2 * max C 0)] with i hi x hx μ
    dsimp only [Function.comp_apply] at hi
    have hxμ : |x μ| ≤ max C 0 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x μ).trans ((hC x hx).trans (le_max_left _ _))
    linarith
  have hm_le : ∀ᶠ i in atTop,
      ‖(∑ μ, S (t i) ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v, f) :: u'))) -
        S (t i) (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u')‖ ≤ η i := by
    filter_upwards [hpos, hN, disjoined_eventually_separate hp hw, hχ_cent, hb]
      with i hpi hNi ⟨hsep, hwcent⟩ hχcent hbi
    exact momentumDefectAtOnM_of_finite o (p (t i)) c hc (β (t i)) (N (t i)) (F (t i)) (S (t i)) Θ
      hpi hNi (hcut (t i)) u u' v f χ σ (η i) hsep hwcent hχc hχcent h1 hdisj hbi
  exact squeeze_zero_norm' hm_le hη

end
end TargetWardSubspace
