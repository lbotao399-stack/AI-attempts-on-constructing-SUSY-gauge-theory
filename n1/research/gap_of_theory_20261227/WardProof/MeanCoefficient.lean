import WardDag.AngularFinite
import WardDag.ScalarPart
import WardDag.UnitaryDense
import WardDag.MeanCoefficient
import WardLib.Turn
import WardLib.UnitaryMean
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
namespace WardProof.MeanCoefficient
open Theory WardLib WardLib.UnitaryMean
variable {T : Theory}

abbrev S3 := Metric.sphere (0 : E4) 1
/-- The normalized measure of the unit sphere. -/
def ν : Measure S3 := ((volume : Measure E4).toSphere Set.univ)⁻¹ • (volume : Measure E4).toSphere

theorem sph_ne : (volume : Measure E4).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  exact mul_ne_zero (by simp) (Metric.measure_ball_pos volume (0 : E4) one_pos).ne'

instance : IsProbabilityMeasure ν :=
  ⟨by rw [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sph_ne (measure_ne_top _ _)]⟩

theorem ave (f : S3 → ℂ) : ⨍ w, f w ∂(volume : Measure E4).toSphere = ∫ w, f w ∂ν := rfl

theorem norm_S3 (w : S3) : ‖(w : E4)‖ = 1 := by simp

theorem shape {w : E4} (hw : ‖w‖ = 1) (S0 : ℝ) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S0) :
    ((s / 2) • w, -((s / 2) • w)) ∈ Theory.Shape (1 / 2) S0 := by
  have nm : ‖(s / 2) • w‖ = s / 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by positivity)]
  have di : dist ((s / 2) • w) (-((s / 2) • w)) = s := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, nm]; norm_num; ring
  refine ⟨fun e => ?_, ?_, ?_, ?_⟩
  · have e' : (s / 2) • w = -((s / 2) • w) := e
    rw [← e', dist_self] at di; exact s0.ne di
  · change dist ((s / 2) • w) (-((s / 2) • w)) ≤ S0; rw [di]; exact s1
  · change ‖(s / 2) • w‖ ≤ _ * dist ((s / 2) • w) (-((s / 2) • w)); rw [di, nm]; linarith
  · change ‖-((s / 2) • w)‖ ≤ _ * dist ((s / 2) • w) (-((s / 2) • w)); rw [di, norm_neg, nm]; linarith

theorem integrable {n m : ℕ} (S : T.ShortDistance n m) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (ℓ : T.L →ₗ[ℂ] ℂ) :
    Integrable (fun w : S3 => S.cAt V W s w) ν ∧ Integrable (fun w : S3 => ℓ (S.dAt V W s w)) ν := by
  have k := S.continuous (1 / 2) V hV W hW ℓ
  have p : Continuous fun w : S3 => (((s / 2) • (w : E4), -((s / 2) • (w : E4))) : E4 × E4) := by fun_prop
  have m (w : S3) : (((s / 2) • (w : E4), -((s / 2) • (w : E4))) : E4 × E4) ∈ Theory.Shape (1 / 2) (S.r₀ (1 / 2)) :=
    shape (norm_S3 w) _ s0 s1
  exact ⟨(k.1.comp_continuous p m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (k.2.comp_continuous p m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

/-- The average of a family of bilinear forms. -/
def avg (F : S3 → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ) (hF : ∀ V W, Integrable (fun w => F w V W) ν) :
    T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun V W => ∫ w, F w V W ∂ν)
    (fun V V' W => by simp only [map_add, LinearMap.add_apply]; exact integral_add (hF V W) (hF V' W))
    (fun c V W => by simp only [map_smul, LinearMap.smul_apply]; exact integral_smul _ _)
    (fun V W W' => by simp only [map_add]; exact integral_add (hF V W) (hF V W'))
    (fun c V W => by simp only [map_smul]; exact integral_smul _ _)

theorem rot_inv (g : SL2 × SL2) (X : T.L) : T.rot g (T.rot g⁻¹ X) = X := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

/-- Covariance of the coefficients under the isometry of a unitary pair. -/
theorem cov_at {n m : ℕ} (S : T.ShortDistance n m) {g : SL2 × SL2} (h1 : g.1.1 ∈ unitary M2)
    (h2 : g.2.1 ∈ unitary M2) {R : E4 ≃ₗᵢ[ℝ] E4} (hR : ∀ w, euc (R w) = g.1.1 * euc w * g.2.1ᵀ) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (s : ℝ) (w : E4) :
    S.cAt (T.rot g V) (T.rot g W) s (R w) = S.cAt V W s w ∧
      S.dAt (T.rot g V) (T.rot g W) s (R w) = T.rot g (S.dAt V W s w) :=
  S.covariant g.1 g.2 h1 h2 ((s / 2) • w) (-((s / 2) • w)) ((s / 2) • R w) (-((s / 2) • R w))
    (by rw [← hR, map_smul]) (by rw [← hR, map_neg, map_smul]) V hV W hW

/-- A bilinear form of two rotated labels is a polynomial in the rotation. -/
theorem pol₂ (h : Core T) (B : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ) {n m : ℕ} {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    Pol fun g => B (T.rot g V) (T.rot g W) := by
  obtain ⟨d, e, f, -, xe⟩ := Pole.coords h n
  obtain ⟨d', e', f', -, xe'⟩ := Pole.coords h m
  have k : Pol fun g => ∑ i, ∑ j, f i (T.rot g V) * f' j (T.rot g W) * B (e i) (e' j) :=
    Pol.sum _ fun i => Pol.sum _ fun j => ((rot_pol h V (f i)).mul (rot_pol h W (f' j))).mul (Pol.const _)
  obtain ⟨p, hp⟩ := k
  exact ⟨p, fun g => (Spread.bilin xe xe' B (h.rot_dim g n V hV) (h.rot_dim g m W hW)).trans (hp g)⟩

/-- The mean at one distance. -/
theorem one (SP : Ward.ScalarPart) (UD : Ward.UnitaryDense) (h : Core T) {n m : ℕ} (S : T.ShortDistance n m)
    {s : ℝ} (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) :
    ∃ (c : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ) (M : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L),
      (∀ V ∈ T.dim n, ∀ W ∈ T.dim m, c V W = ∫ w : S3, S.cAt V W s w ∂ν) ∧
      (∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∀ ℓ : T.L →ₗ[ℂ] ℂ, ℓ (M V W) = ∫ w : S3, ℓ (S.dAt V W s w) ∂ν) ∧
      (∀ g V W, c (T.rot g V) (T.rot g W) = c V W) ∧ (∀ g V W, M (T.rot g V) (T.rot g W) = T.rot g (M V W)) ∧
      ∀ V W, M V W ∈ T.dim S.order := by
  obtain ⟨p, pg, pm, pi⟩ := (SP T h).2 n
  obtain ⟨q, qg, qm, qi⟩ := (SP T h).2 m
  obtain ⟨d, e, f, me, xe⟩ := Pole.coords h S.order
  obtain ⟨c, cv⟩ : ∃ c : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ, ∀ V W, c V W = ∫ w : S3, S.cAt (p V) (q W) s w ∂ν :=
    ⟨avg (fun w => (S.c ((s / 2) • (w : E4)) (-((s / 2) • (w : E4)))).compl₁₂ p q)
      fun V W => (integrable S s0 s1 (pm V) (qm W) 0).1, fun V W => rfl⟩
  obtain ⟨M, Mv⟩ : ∃ M : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L, ∀ V W, M V W =
      ∑ k, (∫ w : S3, f k (S.dAt (p V) (q W) s w) ∂ν) • e k := by
    refine ⟨∑ k, (avg (fun w => ((S.D ((s / 2) • (w : E4)) (-((s / 2) • (w : E4)))).compl₁₂ p q).compr₂ (f k))
      fun V W => (integrable S s0 s1 (pm V) (qm W) (f k)).2).compr₂ (LinearMap.toSpanSingleton ℂ T.L (e k)),
      fun V W => ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply]; rfl
  have Ml (V W) (ℓ : T.L →ₗ[ℂ] ℂ) : ℓ (M V W) = ∫ w : S3, ℓ (S.dAt (p V) (q W) s w) ∂ν := by
    have k (w : S3) : ℓ (S.dAt (p V) (q W) s w) = ∑ k, f k (S.dAt (p V) (q W) s w) * ℓ (e k) := by
      have mem : S.dAt (p V) (q W) s w ∈ T.dim S.order := S.D_mem _ _ _ (pm V) _ (qm W)
      refine (congrArg ℓ (xe _ mem)).trans ?_
      simp only [map_sum, map_smul, smul_eq_mul]
    simp only [k]
    rw [integral_finset_sum _ fun k _ => (integrable S s0 s1 (pm V) (qm W) (f k)).2.mul_const _, Mv]
    simp only [map_sum, map_smul, smul_eq_mul, integral_mul_const]
  have shift (R : E4 ≃ₗᵢ[ℝ] E4) (f : S3 → ℂ) : ∫ w, f (Turn.sph R w) ∂ν = ∫ w, f w ∂ν := Turn.average_sph R f
  have mM (V W) : M V W ∈ T.dim S.order := by
    rw [Mv]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (me k)
  refine ⟨c, M, fun V hV W hW => ?_, fun V hV W hW ℓ => ?_, fun g V W => ?_, fun g V W => ?_, mM⟩
  · rw [cv, pi V hV, qi W hW]
  · rw [Ml, pi V hV, qi W hW]
  · have k (g : SL2 × SL2) : c (T.rot g V) (T.rot g W) = c (T.rot g (p V)) (T.rot g (q W)) := by
      rw [cv, cv, pg, qg, pi _ (h.rot_dim g _ _ (pm V)), qi _ (h.rot_dim g _ _ (qm W))]
    refine (k g).trans (dense UD (pol₂ h c (pm V) (qm W)) (Pol.const (c V W)) (fun g h1 h2 => ?_) g)
    obtain ⟨R, hR⟩ := Turn.isom g h1 h2
    refine (k g).symm.trans ?_
    rw [cv, cv]
    refine (shift R _).symm.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    dsimp only [Turn.sph]
    rw [pg, qg]
    exact (cov_at S (g := g) h1 h2 hR (pm V) (qm W) s w).1
  · refine dual_ext fun ℓ => ?_
    have k (g : SL2 × SL2) : M (T.rot g V) (T.rot g W) = M (T.rot g (p V)) (T.rot g (q W)) := by
      rw [Mv, Mv, pg, qg, pi _ (h.rot_dim g _ _ (pm V)), qi _ (h.rot_dim g _ _ (qm W))]
    rw [k]
    refine dense UD (pol₂ h (M.compr₂ ℓ) (pm V) (qm W)) (rot_pol h (M V W) ℓ) (fun g h1 h2 => ?_) g
    obtain ⟨R, hR⟩ := Turn.isom g h1 h2
    rw [LinearMap.compr₂_apply, ← k, Ml]
    refine Eq.trans ?_ (Ml V W (ℓ ∘ₗ T.rot g)).symm
    refine (shift R _).symm.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    dsimp only [Turn.sph]
    rw [pg, qg]
    exact congrArg ℓ (cov_at S (g := g) h1 h2 hR (pm V) (qm W) s w).2

/-- A label is in a subspace if each functional that kills the subspace kills the label. -/
theorem mem_of_dual (U : Submodule ℂ T.L) {X : T.L} (H : ∀ ℓ : T.L →ₗ[ℂ] ℂ, (∀ V ∈ U, ℓ V = 0) → ℓ X = 0) : X ∈ U := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  refine H (ℓ ∘ₗ U.mkQ) fun V hV => ?_
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hV, map_zero]

theorem turn (w w' : E4) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) : ∃ g : SL2 × SL2, g.1.1 ∈ unitary M2 ∧
    g.2.1 ∈ unitary M2 ∧ euc w' = g.1.1 * euc w * g.2.1ᵀ := by
  refine ⟨(Pole.A w' hw' * (Pole.A w hw)⁻¹, 1), ?_, one_mem _, ?_⟩
  · exact mul_mem (Pole.A_unitary w' hw') (Spread.inv_unitary (Pole.A_unitary _ _))
  · have k : (Pole.A w hw)⁻¹.1 * euc w = 1 := congrArg Subtype.val (inv_mul_cancel (Pole.A w hw))
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.SpecialLinearGroup.coe_one, transpose_one, mul_one]
    rw [Matrix.mul_assoc, k, mul_one]; rfl

end WardProof.MeanCoefficient
open WardProof WardProof.MeanCoefficient Theory

/-- N8. N6 is not used: continuity of the coefficients is enough. -/
theorem WardProof.MeanCoefficient (_ : Ward.AngularFinite) (SP : Ward.ScalarPart) (UD : Ward.UnitaryDense) :
    Ward.MeanCoefficient := by
  intro T h n m S
  classical
  choose c M hc hM cc cM dM using fun s : {s : ℝ // 0 < s ∧ s ≤ S.r₀ (1 / 2)} => one SP UD h S s.2.1 s.2.2
  let c' (s : ℝ) : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := if hs : 0 < s ∧ s ≤ S.r₀ (1 / 2) then c ⟨s, hs⟩ else 0
  let M' (s : ℝ) : T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L := if hs : 0 < s ∧ s ≤ S.r₀ (1 / 2) then M ⟨s, hs⟩ else 0
  have ce {s} (a : 0 < s) (b : s ≤ S.r₀ (1 / 2)) : c' s = c ⟨s, a, b⟩ := dif_pos ⟨a, b⟩
  have Me {s} (a : 0 < s) (b : s ≤ S.r₀ (1 / 2)) : M' s = M ⟨s, a, b⟩ := dif_pos ⟨a, b⟩
  have mean_c (s) (a : 0 < s) (b : s ≤ S.r₀ (1 / 2)) (V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) :
      c' s V W = ∫ w : S3, S.cAt V W s w ∂ν := by rw [ce a b]; exact hc ⟨s, a, b⟩ V hV W hW
  have mean (s) (a : 0 < s) (b : s ≤ S.r₀ (1 / 2)) (V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m)
      (ℓ : T.L →ₗ[ℂ] ℂ) : ℓ (M' s V W) = ∫ w : S3, ℓ (S.dAt V W s w) ∂ν := by
    rw [Me a b]; exact hM ⟨s, a, b⟩ V hV W hW ℓ
  refine ⟨c', M', ⟨mean_c, mean, fun s g V W => ?_, fun s g V W => ?_⟩, fun s V W => ?_, ?_⟩
  · by_cases hs : 0 < s ∧ s ≤ S.r₀ (1 / 2)
    · rw [ce hs.1 hs.2]; exact cc _ g V W
    · rw [show c' s = 0 from dif_neg hs]; rfl
  · by_cases hs : 0 < s ∧ s ≤ S.r₀ (1 / 2)
    · rw [Me hs.1 hs.2]; exact cM _ g V W
    · rw [show M' s = 0 from dif_neg hs]; exact (map_zero _).symm
  · by_cases hs : 0 < s ∧ s ≤ S.r₀ (1 / 2)
    · rw [Me hs.1 hs.2]; exact dM _ V W
    · rw [show M' s = 0 from dif_neg hs]; exact zero_mem _
  · intro V hV W hW inv s s0 s1 w hw
    have key (w' : S3) : S.cAt V W s w' = S.cAt V W s w ∧ S.dAt V W s w' - S.dAt V W s w ∈ T.nonscalar := by
      obtain ⟨g, h1, h2, hg⟩ := turn w w' hw (norm_S3 w')
      have k := S.covariant g.1 g.2 h1 h2 ((s / 2) • w) (-((s / 2) • w)) ((s / 2) • (w' : E4)) (-((s / 2) • (w' : E4)))
        (by rw [Pole.euc_smul, Pole.euc_smul, hg]; simp)
        (by rw [Pole.euc_neg, Pole.euc_neg, Pole.euc_smul, Pole.euc_smul, hg]; simp) V hV W hW
      rw [show ((g.1, g.2) : SL2 × SL2) = g from rfl, (inv g).1, (inv g).2] at k
      refine ⟨k.1, Submodule.subset_span ⟨g, S.dAt V W s w, ?_⟩⟩
      exact congrArg (· - S.dAt V W s w) k.2
    refine ⟨?_, mem_of_dual _ fun ℓ l0 => ?_⟩
    · rw [mean_c s s0 s1 V hV W hW]
      simp only [(key _).1, integral_const, measure_univ, ENNReal.toReal_one, one_smul, measureReal_def]
    · have e (w' : S3) : ℓ (S.dAt V W s w') = ℓ (S.dAt V W s w) := by
        have := l0 _ (key w').2
        rwa [map_sub, sub_eq_zero] at this
      rw [map_sub, mean s s0 s1 V hV W hW]
      simp only [e, integral_const, measure_univ, ENNReal.toReal_one, one_smul, sub_self, measureReal_def]

end GoT
