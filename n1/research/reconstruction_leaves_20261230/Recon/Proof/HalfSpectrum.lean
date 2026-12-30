import Recon.Proof.Tools
import Recon.Compose.Kernels
import ConeTail

/-! # The node `HalfSpectrum`

For a symbol `f` with compact support in `{p⁰ < 0}` the vectors `f(P) e^{-izH} u(z)` do not depend on `z`: they are holomorphic and constant on the
real axis. At `z = iτ` they are `O(e^{-cτ})`, so `f(P) v = 0`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeDag.FieldNodes

namespace Recon.Half

theorem ofSym_eq {g h : Test} (e : ∀ p, PoincareRep.symbol g p = h p) : Band.ofSym h = g :=
  Band.symbol_inj (funext fun p => by rw [Band.symbol_ofSym, e])

theorem ofSym_sub (g h : Test) : Band.ofSym (g - h) = Band.ofSym g - Band.ofSym h :=
  ofSym_eq fun p => by rw [Band.symbol_sub, Band.symbol_ofSym, Band.symbol_ofSym]; rfl

theorem ofSym_smul (c : ℂ) (g : Test) : Band.ofSym (c • g) = c • Band.ofSym g :=
  ofSym_eq fun p => by rw [SUSYCone.symbol_scalar, Band.symbol_ofSym]; rfl

/-- `e^{-izp⁰} f(p)` for `f` with compact support -/
def fam (f : Test) (hf : HasCompactSupport f) (z : ℂ) : Test :=
  HasCompactSupport.toSchwartzMap (f := fun p : E4 => cexp (-(I * z * (p 0 : ℂ))) * f p) hf.mul_left (by
    have : ContDiff ℝ ∞ fun p : E4 => (p 0 : ℂ) := ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    exact ((contDiff_const.mul this).neg.cexp).mul (f.smooth ⊤))

theorem fam_apply (f : Test) (hf : HasCompactSupport f) (z : ℂ) (p : E4) : fam f hf z p = cexp (-(I * z * (p 0 : ℂ))) * f p := rfl

/-- `-i p⁰ e^{-izp⁰} f(p)`, the derivative -/
def dfam (f : Test) (hf : HasCompactSupport f) (z : ℂ) : Test := (-I) • Band.sym (Band.mom 0 (Band.ofSym (fam f hf z)))

theorem dfam_apply (f : Test) (hf : HasCompactSupport f) (z : ℂ) (p : E4) : dfam f hf z p = -I * p 0 * (cexp (-(I * z * (p 0 : ℂ))) * f p) := by
  change -I * (Band.sym (Band.mom 0 (Band.ofSym (fam f hf z))) : E4 → ℂ) p = _
  rw [Band.coe_sym, Band.symbol_mom, Band.symbol_ofSym, fam_apply]; ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)

theorem op_bound (g : Test) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ p, ‖g p‖ ≤ C) : ‖Band.smear U (Band.ofSym g)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ C0 fun v => SUSYCone.sup_bound (bare H U) _ C (fun p => by rw [Band.symbol_ofSym]; exact h p) v

theorem hasDerivAt (f : Test) (hf : HasCompactSupport f) (z₀ : ℂ) :
    HasDerivAt (fun z => Band.smear U (Band.ofSym (fam f hf z))) (Band.smear U (Band.ofSym (dfam f hf z₀))) z₀ := by
  obtain ⟨M, hM⟩ := hf.isCompact.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := (fam f hf z₀).continuous.bounded_above_of_compact_support (hf.mul_left)
  have M0 : 0 ≤ max M 0 := le_max_right _ _
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set N := max M 0 + 1
  have N0 : 0 < N := by positivity
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun z => ‖z - z₀‖ ^ 2) (Asymptotics.IsBigO.of_bound (C * N ^ 2) ?_)
    (Asymptotics.isLittleO_pow_sub_sub z₀ one_lt_two)
  filter_upwards [Metric.ball_mem_nhds z₀ (inv_pos.mpr N0)] with z hz
  rw [mem_ball_iff_norm] at hz
  have e : Band.smear U (Band.ofSym (fam f hf z)) - Band.smear U (Band.ofSym (fam f hf z₀)) - (z - z₀) • Band.smear U (Band.ofSym (dfam f hf z₀)) =
      Band.smear U (Band.ofSym (fam f hf z - fam f hf z₀ - (z - z₀) • dfam f hf z₀)) := by
    ext v
    rw [ofSym_sub, ofSym_sub, ofSym_smul, Band.smear_sub, Band.smear_sub, Band.smear_smul]; rfl
  rw [e]
  refine op_bound U _ (by positivity) fun p => ?_
  rw [norm_pow, norm_norm]
  have s : (fam f hf z - fam f hf z₀ - (z - z₀) • dfam f hf z₀) p =
      (cexp (-(I * (z - z₀) * (p 0 : ℂ))) - 1 - -(I * (z - z₀) * (p 0 : ℂ))) * fam f hf z₀ p := by
    change fam f hf z p - fam f hf z₀ p - (z - z₀) * dfam f hf z₀ p = _
    rw [dfam_apply, fam_apply, fam_apply,
      show cexp (-(I * z * (p 0 : ℂ))) = cexp (-(I * (z - z₀) * (p 0 : ℂ))) * cexp (-(I * z₀ * (p 0 : ℂ))) by rw [← Complex.exp_add]; congr 1; ring]
    ring
  rw [s, norm_mul]
  by_cases hp : p ∈ tsupport f
  swap
  · rw [show fam f hf z₀ p = 0 by rw [fam_apply, image_eq_zero_of_nmem_tsupport hp, mul_zero], norm_zero, mul_zero]; positivity
  have q : ‖-(I * (z - z₀) * (p 0 : ℂ))‖ ≤ ‖z - z₀‖ * N := by
    rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real]
    gcongr
    have : ‖p 0‖ ≤ ‖p‖ := PiLp.norm_apply_le p 0
    exact this.trans ((hM p hp).trans ((le_max_left M 0).trans (by simp only [N]; linarith)))
  have q1 : ‖z - z₀‖ * N ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hz.le N0.le
    rwa [inv_mul_cancel₀ N0.ne'] at this
  calc _ ≤ (‖z - z₀‖ * N) ^ 2 * C := mul_le_mul ((norm_exp_sub_one_sub_id_le (q.trans q1)).trans (by gcongr)) (hC p) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- On the real axis the translation cancels the phase. -/
theorem real_axis (f : Test) (hf : HasCompactSupport f) (t : ℝ) (v : H) :
    Band.smear U (Band.ofSym (fam f hf t)) (U.trans (t • e0) v) = Band.smear U (Band.ofSym f) v := by
  rw [Band.smear_trans, Band.trans_smear]
  have e : Band.ofSym f = SchwartzMap.compSubConstCLM ℂ (t • e0) (Band.ofSym (fam f hf t)) := by
    refine ofSym_eq fun p => ?_
    rw [symbol_tr, Band.symbol_ofSym, fam_apply, ← mul_assoc, ← Complex.exp_add]
    convert one_mul _
    rw [Complex.exp_eq_one_iff]
    refine ⟨0, ?_⟩
    simp [e0, Fin.succ_ne_zero]
    ring
  rw [e]; rfl

/-- The node for compact symbols -/
theorem compact {v : H} {u : ℂ → H} (c : ContinuousOn u {z | 0 ≤ z.im}) (d : DifferentiableOn ℂ u {z | 0 < z.im})
    (r : ∀ t : ℝ, u t = U.trans (t • e0) v) {C : ℝ} (b : ∀ t : ℝ, 0 ≤ t → ‖u (t * I)‖ ≤ C) (f : Test) (hf : HasCompactSupport f)
    (s : Disjoint (tsupport f) {p | 0 ≤ p 0}) : Band.smear U (Band.ofSym f) v = 0 := by
  have dW : Differentiable ℂ fun z => Band.smear U (Band.ofSym (fam f hf z)) := fun z => (hasDerivAt U f hf z).differentiableAt
  have key : ∀ t : ℝ, 0 ≤ t → Band.smear U (Band.ofSym (fam f hf (t * I))) (u (t * I)) = Band.smear U (Band.ofSym f) v := fun t ht => by
    refine ext_inner_left ℂ fun w => sub_eq_zero.mp ?_
    refine halfPlane (fun z => ⟪w, Band.smear U (Band.ofSym (fam f hf z)) (u z)⟫_ℂ - ⟪w, Band.smear U (Band.ofSym f) v⟫_ℂ) ?_ ?_ (fun t => ?_)
      (t * I) (by simpa using ht)
    · exact (continuousOn_const.inner (dW.continuous.continuousOn.clm_apply c)).sub continuousOn_const
    · exact ((innerSL ℂ w).differentiable.comp_differentiableOn (dW.differentiableOn.clm_apply d)).sub_const _
    · simp only
      rw [r, real_axis, sub_self]
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ p ∈ tsupport f, p 0 ≤ -m := by
    rcases (tsupport f).eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun p hp => by simp [e] at hp⟩
    · obtain ⟨q, hq, hm⟩ := hf.isCompact.exists_isMaxOn ne (f := fun p : E4 => p 0) (by fun_prop)
      have : q 0 < 0 := not_le.mp (Set.disjoint_left.mp s hq)
      exact ⟨-q 0, by linarith, fun p hp => by simpa using hm hp⟩
  obtain ⟨B, hB⟩ := f.continuous.bounded_above_of_compact_support hf
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have est : ∀ t : ℝ, 0 ≤ t → ‖Band.smear U (Band.ofSym f) v‖ ≤ Real.exp (-(m * t)) * B * C := fun t ht => by
    rw [← key t ht]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (op_bound U _ (by positivity) fun p => ?_) (b t ht) (norm_nonneg _) (by positivity))
    rw [fam_apply, norm_mul]
    by_cases hp : p ∈ tsupport f
    swap
    · rw [image_eq_zero_of_nmem_tsupport hp, norm_zero, mul_zero]; positivity
    refine mul_le_mul ?_ (hB p) (norm_nonneg _) (Real.exp_pos _).le
    have e : -(I * (t * I) * (p 0 : ℂ)) = ((t * p 0 : ℝ) : ℂ) := by push_cast; linear_combination (-(t : ℂ) * p 0) * I_mul_I
    rw [e, norm_exp, ofReal_re]
    exact Real.exp_le_exp.mpr (by nlinarith [hm p hp])
  have lim : Tendsto (fun t : ℝ => Real.exp (-(m * t)) * B * C) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop m0)).mul_const B).mul_const C
    simpa using this
  exact norm_le_zero_iff.mp (ge_of_tendsto lim (by filter_upwards [eventually_ge_atTop 0] with t ht using est t ht))

/-- Symbols with compact support are enough, for each vector. -/
theorem of_compact {S : Set E4} {v : H}
    (h : ∀ f : Test, HasCompactSupport f → Disjoint (tsupport f) S → Band.smear U (Band.ofSym f) v = 0) :
    ∀ f : Test, Disjoint (tsupport (PoincareRep.symbol f)) S → ∫ x, f x • U.trans x v = 0 := by
  intro g dg
  change Band.smear U g v = 0
  rw [← Band.ofSym_sym g]
  obtain ⟨χ, k, c⟩ := OddLocal.unit_cut
  have n : 0 ≤ (SchwartzMap.seminorm ℂ 1 0 (Band.sym g) + OddLocal.cost χ (Band.sym g) 1 0) * ‖v‖ := by
    have := (norm_nonneg _).trans (SUSYCone.tail_bound (bare H U) (Band.sym g) χ c 1 one_pos le_rfl v)
    rwa [one_mul] at this
  have z := OddLocal.vanish ((‖Band.smear U (Band.ofSym (Band.sym g)) v‖ : ℝ) : ℂ) n fun a ha a1 => by
    have b := SUSYCone.tail_bound (bare H U) (Band.sym g) χ c a ha a1 v
    have e : Band.smear U (Band.ofSym (OddLocal.cut χ (Band.sym g) a ha)) v = 0 :=
      h _ (OddLocal.cut_compact χ _ a ha k) (Set.disjoint_of_subset_left (OddLocal.cut_support χ _ a ha) (by rwa [Band.coe_sym]))
    rw [ofSym_sub, Band.smear_sub] at b
    change ‖_ - Band.smear U (Band.ofSym (OddLocal.cut χ (Band.sym g) a ha)) v‖ ≤ _ at b
    rw [e, sub_zero, mul_assoc] at b
    simpa using b
  simpa using z

/-- **The node `HalfSpectrum`.** -/
theorem _root_.Recon.halfSpectrum : HalfSpectrum := by
  intro H _ _ _ U v u c d r ⟨C, b⟩
  exact of_compact U fun f hf s => compact U c d r b f hf s

example : HalfSpectrum := halfSpectrum

end Recon.Half
