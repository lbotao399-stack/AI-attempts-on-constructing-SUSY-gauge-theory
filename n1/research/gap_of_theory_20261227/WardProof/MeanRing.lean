import WardDag.StarRing
import WardDag.RadialRules
import WardDag.MeanCoefficient
import WardDag.ScalarPart
import WardDag.MeanRing
import WardLib.Probe
import WardLib.SphereMean
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
namespace WardProof.MeanRing
open Theory SphereMean
variable {T : Theory}

/-- A bound that is uniform in the direction passes to the means. -/
theorem compare {n m n' m' : ℕ} {S : T.ShortDistance n m} {S' : T.ShortDistance n' m'} {c c' M M'}
    (a : S.IsMean c M) (b : S'.IsMean c' M') {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) (s2 : s ≤ S'.r₀ (1 / 2))
    {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (hV' : V ∈ T.dim n') (hW' : W ∈ T.dim m') (P : T.Probe) {B : ℝ}
    (H : ∀ w : E4, ‖w‖ = 1 → ‖P.on (S.cAt V W s w - S'.cAt V W s w) (S.dAt V W s w - S'.dAt V W s w)‖ ≤ B) :
    ‖P.on (c s V W - c' s V W) (M s V W - M' s V W)‖ ≤ B := by
  obtain ⟨i1, i2⟩ := integrable S s0 s1 hV hW P.ev
  obtain ⟨j1, j2⟩ := integrable S' s0 s2 hV' hW' P.ev
  have e : P.on (c s V W - c' s V W) (M s V W - M' s V W) = ∫ w : S3,
      P.on (S.cAt V W s w - S'.cAt V W s w) (S.dAt V W s w - S'.dAt V W s w) ∂ν := by
    have t1 : c s V W = ∫ w : S3, S.cAt V W s w ∂ν := a.mean_c s s0 s1 V hV W hW
    have t2 : c' s V W = ∫ w : S3, S'.cAt V W s w ∂ν := b.mean_c s s0 s2 V hV' W hW'
    have t3 : P.ev (M s V W) = ∫ w : S3, P.ev (S.dAt V W s w) ∂ν := a.mean s s0 s1 V hV W hW P.ev
    have t4 : P.ev (M' s V W) = ∫ w : S3, P.ev (S'.dAt V W s w) ∂ν := b.mean s s0 s2 V hV' W hW' P.ev
    simp only [Probe.on, map_sub]
    have k := integral_add ((i1.sub j1).const_mul P.lam) (i2.sub j2)
    simp only [Pi.sub_apply] at k
    rw [k, integral_const_mul, integral_sub i1 j1, integral_sub i2 j2, t1, t2, t3, t4]
  rw [e]
  have H' (w : S3) := H w (norm_S3 w)
  refine (norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall H')).trans ?_
  simp [measureReal_def]

theorem pair_eq (s : ℝ) : pair s = (s / 2) • (EuclideanSpace.single 1 1 : E4) := by
  ext i; simp [pair, EuclideanSpace.single_apply]

end WardProof.MeanRing
open WardProof WardProof.MeanRing Theory

/-- N9. -/
theorem WardProof.MeanRing (SR : Ward.StarRing) (RR : Ward.RadialRules) (MC : Ward.MeanCoefficient)
    (SP : Ward.ScalarPart) : Ward.MeanRing := by
  intro T h v cv
  obtain ⟨S₀, v', v0, cv', Y, E, δ, K, d0, hY, hD, hI, ⟨C₁, h1⟩, hE⟩ := SR T h
  obtain rfl := Probe.condensate_unique cv cv'
  refine ⟨v0, fun n m S c M hn hm mean => ⟨Y, hY, fun P => ?_⟩⟩
  have f6 := h.φ_dim.2
  obtain ⟨c₀, M₀, mean₀, -, last⟩ := MC T h 6 6 S₀
  obtain ⟨C₂, δ₂, r₂, d2, r2, h2⟩ := (RR T h 6 6 n m S (by omega) (by omega) T.φb f6 T.φb f6).1 S₀ P
  obtain ⟨C₃, h3⟩ := hE P.ev
  have inv (g) : T.rot g T.φb = T.φb := (h.φ_scalar g).2
  refine ⟨|C₂| + ‖P.lam‖ * |C₁| + |C₃|, min δ δ₂, min (min 1 r₂) (min (S.r₀ (1 / 2)) (S₀.r₀ (1 / 2))), lt_min d0 d2,
    lt_min (lt_min one_pos r2) (lt_min (S.r₀_pos _) (S₀.r₀_pos _)), fun s s0 sr _ _ => ?_⟩
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ : (s ≤ 1 ∧ s ≤ r₂) ∧ s ≤ S.r₀ (1 / 2) ∧ s ≤ S₀.r₀ (1 / 2) := by
    simpa only [le_min_iff] using sr
  obtain ⟨k1, k2⟩ := last T.φb f6 T.φb f6 (fun g => ⟨inv g, inv g⟩) s s0 s4 (EuclideanSpace.single 1 1) (by simp)
  simp only [ShortDistance.cAt, ShortDistance.dAt, ← pair_eq] at k1 k2
  -- the mean of the reference expansion is the invariant label of the ring relation
  have key : M₀ s T.φb T.φb = T.δ 0 (Y s) + E s := by
    rw [← sub_eq_zero]
    refine Probe.scalar_nonscalar SP h ?_ fun g => ?_
    · have := sub_mem (hD s s0) k2
      convert this using 1; abel
    · rw [map_sub, hI s s0 g, ← mean₀.cov, inv]
  have p1 : s ^ δ ≤ s ^ min δ δ₂ := Real.rpow_le_rpow_of_exponent_ge s0 s1 (min_le_left _ _)
  have p2 : s ^ δ₂ ≤ s ^ min δ δ₂ := Real.rpow_le_rpow_of_exponent_ge s0 s1 (min_le_right _ _)
  have up {C x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ s ^ min δ δ₂) : C * x ≤ |C| * s ^ min δ δ₂ :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans (mul_le_mul_of_nonneg_left hx (abs_nonneg C))
  have q0 (a : ℝ) : 0 ≤ s ^ a := Real.rpow_nonneg s0.le a
  have b1 := (compare mean mean₀ s0 s3 s4 (h.dim_mono (by omega) f6) (h.dim_mono (by omega) f6) f6 f6 P
    fun w hw => h2 s s0 s2 w hw).trans (up (q0 _) p2)
  have b2 : ‖c₀ s T.φb T.φb - v ^ 2‖ ≤ |C₁| * s ^ min δ δ₂ := by
    rw [← k1]; exact (h1 s s0 s1).trans (up (q0 _) p1)
  have b3 : ‖P.ev (E s)‖ ≤ |C₃| * s ^ min δ δ₂ := (h3 s s0 s1).1.trans (up (q0 _) p1)
  have e : P.on (c s T.φb T.φb - v ^ 2) (M s T.φb T.φb - T.δ 0 (Y s)) =
      P.on (c s T.φb T.φb - c₀ s T.φb T.φb) (M s T.φb T.φb - M₀ s T.φb T.φb) +
        P.lam * (c₀ s T.φb T.φb - v ^ 2) + P.ev (E s) := by
    simp only [Probe.on, key, map_sub, map_add]; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, add_mul, add_mul, mul_assoc]
  exact add_le_add (add_le_add b1 (mul_le_mul_of_nonneg_left b2 (norm_nonneg _))) b3

end GoT
