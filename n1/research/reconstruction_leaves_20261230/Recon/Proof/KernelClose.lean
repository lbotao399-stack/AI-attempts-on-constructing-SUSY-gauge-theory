import Recon.Proof.KernelTurned
import LatticeDag.Neutral.Forms

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

theorem u_cont : ContinuousOn UnitaryMean.u {x | x ≠ 0} := by
  have ce : Continuous euc := by unfold euc; fun_prop
  have c : ContinuousOn (fun x : E4 => ((‖x‖⁻¹ : ℝ) : ℂ) • euc x) {x | x ≠ 0} :=
    ContinuousOn.smul (continuous_ofReal.comp_continuousOn (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx)) ce.continuousOn
  refine continuousOn_iff_continuous_restrict.2 ((Continuous.subtype_mk (p := fun A : M2 => A.det = 1)
    (continuousOn_iff_continuous_restrict.1 c) (fun x => ?_)).congr fun x => ?_)
  · have := (UnitaryMean.u x).2; rwa [UnitaryMean.u_val x.2] at this
  · exact Subtype.ext (UnitaryMean.u_val x.2).symm

/-- N3, without local compactness it would need the tube lemma; with it a compact neighbourhood is enough. -/
theorem mean_continuous : MeanContinuous := by
  intro X _ _ F hF
  have slice (x : X) : ContinuousOn (F x) Uni :=
    hF.comp (f := fun g : SL2 × SL2 => (x, g)) (by fun_prop) fun g hg => hg
  have ne : ∀ᵐ x ∂UnitaryMean.μ₁, x ≠ 0 := ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))
  have n1 : ∀ᵐ p ∂UnitaryMean.ν, p.1 ≠ 0 ∧ p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae ne).and (Measure.quasiMeasurePreserving_snd.ae ne)
  have oS : IsOpen {p : E4 × E4 | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)
  have meas (x : X) : AEStronglyMeasurable (fun p : E4 × E4 => F x (UnitaryMean.u p.1, UnitaryMean.u p.2)) UnitaryMean.ν := by
    have c : ContinuousOn (fun p : E4 × E4 => F x (UnitaryMean.u p.1, UnitaryMean.u p.2)) {p | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
      (slice x).comp (f := fun p : E4 × E4 => (UnitaryMean.u p.1, UnitaryMean.u p.2))
        ((u_cont.comp continuousOn_fst fun p hp => hp.1).prodMk (u_cont.comp continuousOn_snd fun p hp => hp.2))
        fun p _ => ⟨UnitaryMean.u_unitary _, UnitaryMean.u_unitary _⟩
    have := c.aestronglyMeasurable (μ := UnitaryMean.ν) oS.measurableSet
    have e : UnitaryMean.ν.restrict {p : E4 × E4 | p.1 ≠ 0 ∧ p.2 ≠ 0} = UnitaryMean.ν := Measure.restrict_eq_self_of_ae_mem n1
    rwa [e] at this
  have bound (x₀ : X) : ∃ M : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ g ∈ Uni, ‖F x g‖ ≤ M := by
    obtain ⟨k, hk, hx⟩ := exists_compact_mem_nhds x₀
    obtain ⟨M, hM⟩ := (hk.prod uni_compact).exists_bound_of_continuousOn (hF.mono fun p hp => hp.2)
    exact ⟨M, by filter_upwards [hx] with x h g hg using hM (x, g) ⟨h, hg⟩⟩
  constructor
  · intro x
    obtain ⟨M, hM⟩ := bound x
    exact (integrable_const M).mono' (meas x) (Eventually.of_forall fun p => hM.self_of_nhds _ ⟨UnitaryMean.u_unitary _, UnitaryMean.u_unitary _⟩)
  · refine continuous_iff_continuousAt.2 fun x₀ => ?_
    obtain ⟨M, hM⟩ := bound x₀
    unfold UnitaryMean.m
    refine continuousAt_const.mul (continuousAt_of_dominated (bound := fun _ => M) (Eventually.of_forall meas) ?_ (integrable_const M) ?_)
    · filter_upwards [hM] with x h
      exact Eventually.of_forall fun p => h _ ⟨UnitaryMean.u_unitary _, UnitaryMean.u_unitary _⟩
    · refine Eventually.of_forall fun p => Continuous.continuousAt ?_
      exact continuous_iff_continuousOn_univ.2 (hF.comp (f := fun x : X => (x, (UnitaryMean.u p.1, UnitaryMean.u p.2))) (by fun_prop)
        fun x _ => ⟨UnitaryMean.u_unitary _, UnitaryMean.u_unitary _⟩)

/-- N5. -/
theorem close_all : CloseAll := by
  intro T ω δ κ r ρ D D' V W δ0 r0 ρ0 kr hD hg hc ℓ
  obtain ⟨C, s, s0, hC⟩ := hc ℓ
  obtain ⟨C', N, hC'⟩ := hg.2 ℓ
  let k : Set (E4 × E4) := {p | s ≤ dist p.1 p.2 ∧ dist p.1 p.2 ≤ r ∧ ‖p.1‖ ≤ κ * dist p.1 p.2 ∧ ‖p.2‖ ≤ κ * dist p.1 p.2}
  have b (p) (hp : p ∈ k) : ‖p.1‖ ≤ κ * r ∧ ‖p.2‖ ≤ κ * r := by
    have d : 0 < dist p.1 p.2 := s0.trans_le hp.1
    have κ0 : 0 ≤ κ := by by_contra h; push_neg at h; nlinarith [norm_nonneg p.1, hp.2.2.1]
    have := mul_le_mul_of_nonneg_left hp.2.1 κ0
    exact ⟨hp.2.2.1.trans this, hp.2.2.2.trans this⟩
  have ck : IsCompact k := by
    refine (isCompact_closedBall (0 : E4 × E4) (κ * r)).of_isClosed_subset ?_ fun p hp => ?_
    · have c1 : Continuous fun p : E4 × E4 => dist p.1 p.2 := by fun_prop
      exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
        ((isClosed_le continuous_fst.norm (continuous_const.mul c1)).inter (isClosed_le continuous_snd.norm (continuous_const.mul c1))))
    · rw [mem_closedBall_zero_iff]; exact max_le (b p hp).1 (b p hp).2
  have kn : k ⊆ Near ρ := fun p hp => ⟨dist_pos.1 (s0.trans_le hp.1), (b p hp).1.trans_lt kr, (b p hp).2.trans_lt kr⟩
  obtain ⟨M, hM⟩ := ck.exists_bound_of_continuousOn ((hD ℓ).mono kn)
  have sN : 0 < s ^ N := by positivity
  have sd : 0 < s ^ δ := Real.rpow_pos_of_pos s0 δ
  refine ⟨max |C| ((|M| + |C'| / s ^ N) / s ^ δ), fun x y hp => ?_⟩
  have d0 : 0 < dist x y := dist_pos.2 hp.1
  have dd : 0 < dist x y ^ δ := Real.rpow_pos_of_pos d0 δ
  rcases le_or_gt (dist x y) s with h | h
  · refine (hC x y ⟨hp.1, h, hp.2.2⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_left _ _)) dd.le)
  · have a := hM (x, y) ⟨h.le, hp.2⟩
    have a' := hC' x y hp
    have a'' : C' / dist x y ^ N ≤ |C'| / s ^ N :=
      (div_le_div_of_nonneg_right (le_abs_self C') (by positivity)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) sN (pow_le_pow_left₀ s0.le h.le N))
    have e : s ^ δ ≤ dist x y ^ δ := Real.rpow_le_rpow s0.le h.le δ0.le
    rw [map_sub]
    calc _ ≤ |M| + |C'| / s ^ N := (norm_sub_le _ _).trans (add_le_add (a.trans (le_abs_self M)) (a'.trans a''))
      _ = (|M| + |C'| / s ^ N) / s ^ δ * s ^ δ := (div_mul_cancel₀ _ sd.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) e sd.le ((abs_nonneg C).trans (le_max_left _ _))

/-- N6. -/
theorem growth_pass : GrowthPass := by
  intro T ω δ κ r D D' V W δ0 r0 hg hc
  refine ⟨hg.1, fun ℓ => ?_⟩
  obtain ⟨C, hC⟩ := hc ℓ
  obtain ⟨C', N, hC'⟩ := hg.2 ℓ
  refine ⟨C' + |C| * r ^ δ * r ^ N, N, fun x y hp => ?_⟩
  have d0 : 0 < dist x y := dist_pos.2 hp.1
  have e : dist x y ^ δ ≤ r ^ δ := Real.rpow_le_rpow d0.le hp.2.1 δ0.le
  have e' : dist x y ^ N ≤ r ^ N := pow_le_pow_left₀ d0.le hp.2.1 N
  have rd : 0 ≤ r ^ δ := Real.rpow_nonneg r0.le _
  rw [add_div]
  have k : ℓ (D x y V W) = ℓ (D' x y V W) + ℓ (D x y V W - D' x y V W) := by rw [map_sub]; ring
  rw [k]
  refine (norm_add_le _ _).trans (add_le_add (hC' x y hp) ((hC x y hp).trans ?_))
  rw [le_div_iff₀ (by positivity)]
  calc C * dist x y ^ δ * dist x y ^ N ≤ |C| * r ^ δ * r ^ N :=
    mul_le_mul (mul_le_mul (le_abs_self C) e (Real.rpow_nonneg d0.le _) (abs_nonneg _)) e' (by positivity) (by positivity)

/-- N8. -/
theorem energy_pass : EnergyPass := by
  intro T b o weight
  obtain ⟨N, C, Φ, h1, h2, -⟩ := NeutralExp.forms b
  obtain ⟨k, e, f, he, xe⟩ := NeutralExp.Avg.coords b o
  let w' := max weight (Finset.univ.sup fun i => N (e i))
  refine ⟨w', fun ω δ κ r D D' V W δ0 r0 mem hc ⟨C₀, hC₀⟩ => ?_⟩
  choose c hcl using fun i => hc (f i)
  refine ⟨|C₀| + ∑ i, |c i| * |C (e i)|, fun x y hp x0 y0 B b₁ n hB hb hn v w => ?_⟩
  have uq : b₁ w v = Φ (D x y V W) w v := by
    obtain ⟨E, hE⟩ := exists_shrinks (0 : E4)
    exact tendsto_nhds_unique (hb E hE v w) (h2 _ E hE v w)
  have g := hC₀ x y hp x0 y0 B (Φ (D' x y V W)) n hB (h2 _) hn v w
  have d0 : 0 ≤ dist x y ^ δ := Real.rpow_nonneg dist_nonneg _
  let A := ‖(T.U.energy w' w : T.H)‖ * ‖(T.U.energy w' v : T.H)‖
  have up {j : ℕ} (hj : j ≤ w') : ‖(T.U.energy j w : T.H)‖ * ‖(T.U.energy j v : T.H)‖ ≤ A :=
    mul_le_mul (Sectors.energy_mono b.spectrum hj w) (Sectors.energy_mono b.spectrum hj v) (norm_nonneg _) (norm_nonneg _)
  have A0 : 0 ≤ A := by positivity
  have dif : ‖Φ (D' x y V W) w v - Φ (D x y V W) w v‖ ≤ (∑ i, |c i| * |C (e i)|) * dist x y ^ δ * A := by
    have m : D x y V W - D' x y V W ∈ T.dim o := sub_mem (mem x y).1 (mem x y).2
    have k : Φ (D' x y V W) w v - Φ (D x y V W) w v = -∑ i, f i (D x y V W - D' x y V W) * Φ (e i) w v := by
      have : Φ (D x y V W - D' x y V W) w v = ∑ i, f i (D x y V W - D' x y V W) * Φ (e i) w v := by
        conv_lhs => rw [xe _ m]
        simp [map_sum, Finset.sum_apply]
      rw [← this, map_sub]; simp
    rw [k, norm_neg, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    have a := hcl i x y hp
    have a' := h1 (e i) w v
    rw [mul_assoc] at a'
    calc _ ≤ (|c i| * dist x y ^ δ) * (|C (e i)| * A) := by
          refine mul_le_mul (a.trans (mul_le_mul_of_nonneg_right (le_abs_self _) d0)) (a'.trans ?_) (norm_nonneg _) (by positivity)
          exact mul_le_mul (le_abs_self _) (up ((Finset.le_sup (f := fun i => N (e i)) (Finset.mem_univ i)).trans (le_max_right _ _)))
            (by positivity) (abs_nonneg _)
      _ = _ := by ring
  rw [uq]
  have k : B w v - n * ⟪(w : T.H), (v : T.H)⟫_ℂ - Φ (D x y V W) w v =
      (B w v - n * ⟪(w : T.H), (v : T.H)⟫_ℂ - Φ (D' x y V W) w v) + (Φ (D' x y V W) w v - Φ (D x y V W) w v) := by ring
  rw [k]
  have g' : ‖B w v - n * ⟪(w : T.H), (v : T.H)⟫_ℂ - Φ (D' x y V W) w v‖ ≤ |C₀| * dist x y ^ δ * A := by
    refine g.trans ?_
    rw [mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) d0) (up (le_max_left _ _)) (by positivity) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add g' dif).trans (le_of_eq ?_))
  simp only [A]; ring

end Recon.Regular
#print axioms Recon.Regular.mean_continuous
#print axioms Recon.Regular.close_all
#print axioms Recon.Regular.growth_pass
#print axioms Recon.Regular.energy_pass
