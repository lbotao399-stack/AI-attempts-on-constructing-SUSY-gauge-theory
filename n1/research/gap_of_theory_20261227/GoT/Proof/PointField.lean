import GoT.Compat
import GoT.Lib.Point
import GoT.Stmt.PointField

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

open GoT GoT.Point in
theorem GoT.Proof.PointField : GoT.Stmt.LowEnergy → GoT.Stmt.EnergyDense →
    GoT.Stmt.TransferSupport → GoT.Stmt.PointField := by
  intro low den sup T h V
  obtain ⟨k, k1, k2⟩ := exists_plateau
  obtain ⟨N, C, b⟩ := term_bound h low den V k k2
  have sm (w v) : Summable (term h V k w v) :=
    Summable.of_norm_bounded _ (wt_summable.mul_left _) (b w v)
  let Φ : T.U.smooth →ₗ⋆[ℂ] T.U.smooth →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun w v => ∑' i, term h V k w v i)
      (fun w w' v => by
        rw [← (sm w v).tsum_add (sm w' v)]
        exact tsum_congr fun i => by simp [term, elt_apply])
      (fun c w v => by
        rw [smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by simp [term, elt_apply, mul_comm])
      (fun w v v' => by
        rw [← (sm w v).tsum_add (sm w v')]
        exact tsum_congr fun i => by simp [term, elt_apply])
      (fun c w v => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun i => by simp [term, elt_apply])
  have hΦ (w v) : Φ w v = ∑' i, term h V k w v i := rfl
  have b' (w v) (x : E4) (i) : ‖term h V k (T.U.move (-x) w) (T.U.move (-x) v) i‖ ≤
      C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖ * wt i := by
    have := b (T.U.move (-x) w) (T.U.move (-x) v) i
    rwa [energy_move, energy_move] at this
  have ct (w v) (i) : Continuous fun x => term h V k (T.U.move (-x) w) (T.U.move (-x) v) i := by
    obtain ⟨D, S, -, e⟩ := elt_sn h V (d T.U h.spectrum i.1 w) (d T.U h.spectrum i.2 v)
    simp only [term_move]
    exact cont_tr _ S D e _
  refine ⟨N, C * ∑' i, wt i, Φ, fun w v => ?_, fun w v => ⟨?_, fun f => ?_⟩⟩
  · rw [hΦ]
    refine (tsum_of_norm_bounded (wt_summable.hasSum.mul_left _) (b w v)).trans (le_of_eq ?_)
    ring
  · simp only [hΦ]
    exact continuous_tsum (ct w v) (wt_summable.mul_left _) fun i x => b' w v x i
  · simp only [hΦ]
    set K := C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖ with hK
    have s := hasSum_integral_of_dominated_convergence (μ := volume)
      (F := fun i x => f x * term h V k (T.U.move (-x) w) (T.U.move (-x) v) i)
      (f := fun x => f x * ∑' i, term h V k (T.U.move (-x) w) (T.U.move (-x) v) i)
      (fun i x => ‖f x‖ * (K * wt i))
      (fun i => (f.continuous.mul (ct w v i)).aestronglyMeasurable)
      (fun i => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (b' w v x i) (norm_nonneg _))
      (Eventually.of_forall fun x => (wt_summable.mul_left _).mul_left _)
      (by
        simp only [tsum_mul_left]
        exact f.integrable.norm.mul_const _)
      (Eventually.of_forall fun x => (sm _ _).hasSum.mul_left _)
    simp only [term_int h sup V k k1] at s
    have r : Tendsto (fun n : ℕ => Finset.range (n + 1) ×ˢ Finset.range (n + 1)) atTop atTop := by
      refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun x => ⟨x.1 + x.2, ?_⟩
      · exact Finset.product_subset_product (Finset.range_mono (by omega))
          (Finset.range_mono (by omega))
      · simp only [Finset.mem_product, Finset.mem_range]; omega
    exact tendsto_nhds_unique (sum_bands h low den V w v f) (s.comp r)
