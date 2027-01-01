import GoT.Lib.Move
import GoT.Proof.CalculusLaws
import GoT.Stmt.EnergyDense
import GoT.Stmt.JointSpectrum
import WardDag.SpectrumModel
import XuGap.WeightedRay

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace

open Complex Filter Topology MeasureTheory

namespace GoT.WardProof.SpectrumModel

open GoT Ward

/-! ## Change of variables -/

theorem low_cont : Continuous lowMomentum := by
  have h := XuGap.splitPosition_continuous
  exact h.fst.prodMk h.snd.neg

theorem bdd {f} (hf : XuGap.BoundedSymbol f) : BddSymbol fun p => f (lowMomentum p) :=
  ⟨hf.1.comp low_cont.measurable, hf.2.imp fun _ h p => h _⟩

theorem low_norm (p : E4) : ‖(lowMomentum p).2‖ ^ 2 = spaceSq p := by
  rw [lowMomentum, norm_neg, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [XuGap.splitPosition, spaceSq]

theorem wave (x p : E4) : XuGap.translationWave (XuGap.splitPosition x) (lowMomentum p) = character x p := by
  simp only [XuGap.translationWave, XuGap.timePhase, lowMomentum, XuGap.splitPosition, inner_neg_right,
    PiLp.inner_apply, character]
  congr 1
  simp [Fin.sum_univ_three]
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}

def joint (K : U.Calculus) : XuGap.JointSpectrum H where
  μ v := (K.μ v).map lowMomentum
  finite v := by have := K.finite v; infer_instance
  future v := by
    rw [Measure.map_apply low_cont.measurable (measurableSet_lt measurable_fst measurable_snd.norm)]
    refine measure_mono_null (fun p hp => ?_) (K.support v)
    intro c
    refine absurd (le_of_sq_le_sq ?_ c.1) (not_le.mpr hp)
    rw [low_norm]; exact c.2
  read f := K.read fun p => f (lowMomentum p)
  one := K.one
  zero := by simpa using K.smul 0 (fun _ => 1) ⟨measurable_const, 1, by simp⟩
  scale z f hf := K.smul z _ (bdd hf)
  sub {f g} hf hg := by
    have n : BddSymbol fun p => (-1 : ℂ) * g (lowMomentum p) := by
      obtain ⟨m, C, b⟩ := bdd hg
      exact ⟨m.const_mul _, C, fun p => by simpa using b p⟩
    have k := K.add _ _ (bdd hf) n
    rw [K.smul _ _ (bdd hg), neg_one_smul, ← sub_eq_add_neg] at k
    rw [← k]; congr 1; funext p; ring
  mul hf hg := K.mul _ _ (bdd hf) (bdd hg)
  starLaw hf := K.star _ (bdd hf)
  cost hf C h := K.bound _ (bdd hf) C fun p => h _
  measure {f} hf v := by
    rw [integral_map low_cont.aemeasurable hf.1.aestronglyMeasurable]
    exact K.measure _ (bdd hf) v
  square {f} hf v := by
    rw [integral_map low_cont.aemeasurable (hf.1.norm.pow_const 2).aestronglyMeasurable]
    exact K.square _ (bdd hf) v

/-! ## Bands -/

variable (K : U.Calculus)

def B (j : ℕ) : H →L[ℂ] H := (joint K).resolution.band j

theorem B_eq (j : ℕ) : B K j = K.read fun p => XuGap.sliceSymbol j (lowMomentum p) := rfl

theorem β_bdd (j : ℕ) : BddSymbol fun p => XuGap.sliceSymbol j (lowMomentum p) := bdd (XuGap.slice_bounded j)

theorem B_low (j : ℕ) (v : H) : B K j v ∈ U.low (j + 1) := by
  rw [K.low, B_eq]
  have k := congrArg (fun A : H →L[ℂ] H => A v) (K.mul _ _ (CalculusLaws.ind_bdd (j + 1)) (β_bdd j))
  refine k.symm.trans ?_
  congr 2; funext p
  by_cases h : p 0 ≤ (j : ℝ) + 1
  · simp [h]
  · have : ¬ (lowMomentum p).1 ≤ (j : ℝ) + 1 := h
    simp [XuGap.sliceSymbol, this]

theorem B_trans (j : ℕ) (x : E4) (v : H) : U.trans x (B K j v) = B K j (U.trans x v) := by
  rw [← K.trans, ← K.trans, B_eq]
  have a := congrArg (fun A : H →L[ℂ] H => A v) (K.mul _ _ (CalculusLaws.character_bdd x) (β_bdd j))
  have b := congrArg (fun A : H →L[ℂ] H => A v) (K.mul _ _ (β_bdd j) (CalculusLaws.character_bdd x))
  refine a.symm.trans (Eq.trans ?_ b)
  congr 2; funext p; ring

theorem B_perp (j : ℕ) (v w : H) (hw : w ∈ U.low j) (hj : j ≠ 0) : ⟪w, B K j v⟫_ℂ = 0 := by
  rw [K.low] at hw
  rw [← hw, K.star _ (CalculusLaws.ind_bdd _), B_eq]
  have i : BddSymbol fun p => conj (({p : E4 | p 0 ≤ (j : ℝ)}.indicator 1 : E4 → ℂ) p) := by
    obtain ⟨m, C, b⟩ := CalculusLaws.ind_bdd (j : ℝ)
    exact ⟨Complex.continuous_conj.measurable.comp m, C, fun p => by simpa using b p⟩
  have k := congrArg (fun A : H →L[ℂ] H => A v) (K.mul _ _ i (β_bdd j))
  have z : (fun p => conj (({p : E4 | p 0 ≤ (j : ℝ)}.indicator 1 : E4 → ℂ) p) *
      XuGap.sliceSymbol j (lowMomentum p)) = fun _ => 0 := by
    funext p
    by_cases h : p 0 ≤ (j : ℝ)
    · have : ¬ (j : ℝ) < (lowMomentum p).1 := not_lt.mpr h
      simp [XuGap.sliceSymbol, this, hj]
    · simp [h]
  rw [z, show K.read (fun _ => 0) = 0 from (joint K).zero] at k
  rw [show K.read _ (K.read _ v) = 0 from k.symm, inner_zero_right]

/-- Bands commute with the generators. -/
theorem gen_B (e : E4) (j : ℕ) (v u : U.smooth) (h : (u : H) = B K j v) : (U.gen e u : H) = B K j (U.gen e v) := by
  have d (w : U.smooth) : HasFDerivAt (fun x => U.trans x (w : H)) (fderiv ℝ (fun x => U.trans x (w : H)) 0) 0 :=
    ((ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x (w : H) from w.2)
      (by simp)).differentiableAt (x := (0 : E4))).hasFDerivAt
  have a := ((B K j).restrictScalars ℝ).hasFDerivAt.comp (0 : E4) (d v)
  have b := d u
  have q : (fun x => U.trans x (u : H)) = fun x => B K j (U.trans x (v : H)) := by
    funext x; rw [h, B_trans]
  rw [q] at b
  have c := b.unique a
  change fderiv ℝ (fun x => U.trans x (u : H)) 0 e = _
  rw [q]
  exact congrArg (fun T : E4 →L[ℝ] H => T e) c

theorem P_B (μ) (j : ℕ) (v u : U.smooth) (h : (u : H) = B K j v) : (U.P μ u : H) = B K j (U.P μ v) := by
  simp only [PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, map_smul, gen_B K _ j v u h]

/-! ## Smooth orbits have rapid bands -/

theorem rapid_of_smooth (sp : U.SpectrumIn forwardCone) (ED : Stmt.EnergyDense) {v : H} (hv : v ∈ U.smooth) :
    v ∈ (joint K).resolution.smooth := by
  obtain ⟨-, pos, gap, -⟩ := ED H U sp
  have step (j : ℕ) (v : U.smooth) : (1 + (j : ℝ)) * ‖B K j v‖ ≤ ‖B K j ((1 + U.P 0) v : U.smooth)‖ := by
    let w : U.smooth := ⟨B K j v, Band.low_le_smooth U sp _ (B_low K j v)⟩
    have e : (((1 + U.P 0) w : U.smooth) : H) = B K j ((1 + U.P 0) v : U.smooth) := by
      simp only [LinearMap.add_apply, Module.End.one_apply, Submodule.coe_add, map_add, P_B K 0 j v w rfl]
      rfl
    have g : (j : ℝ) * ‖(w : H)‖ ^ 2 ≤ (⟪(w : H), (U.P 0 w : H)⟫_ℂ).re := by
      by_cases hj : j = 0
      · subst hj; simpa using pos w
      · exact gap j (Nat.cast_nonneg j) w fun x hx => B_perp K j v x hx hj
    have c := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (w : H) ((1 + U.P 0) w : U.smooth))
    have s : (⟪(w : H), (((1 + U.P 0) w : U.smooth) : H)⟫_ℂ).re = ‖(w : H)‖ ^ 2 + (⟪(w : H), (U.P 0 w : H)⟫_ℂ).re := by
      simp only [LinearMap.add_apply, Module.End.one_apply, Submodule.coe_add, inner_add_right, Complex.add_re]
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [s] at c
    rw [← e]
    change (1 + (j : ℝ)) * ‖(w : H)‖ ≤ _
    by_cases z : ‖(w : H)‖ = 0
    · rw [z, mul_zero]; exact norm_nonneg _
    · have z' : 0 < ‖(w : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
      refine le_of_mul_le_mul_left ?_ z'
      nlinarith
  intro p
  suffices h : ∀ (v : U.smooth) (j : ℕ), (1 + (j : ℝ)) ^ p * ‖B K j v‖ ≤ ‖(U.energy p v : H)‖ from ⟨_, h ⟨v, hv⟩⟩
  induction p with
  | zero =>
    intro v j
    simpa [PoincareRep.energy] using ((B K j).le_of_opNorm_le ((joint K).resolution.contract j) (v : H))
  | succ p ih =>
    intro v j
    calc _ = (1 + (j : ℝ)) ^ p * ((1 + (j : ℝ)) * ‖B K j v‖) := by ring
      _ ≤ (1 + (j : ℝ)) ^ p * ‖B K j ((1 + U.P 0) v : U.smooth)‖ := by gcongr; exact step j v
      _ ≤ _ := ih _ j
      _ = _ := by rw [PoincareRep.energy, PoincareRep.energy, pow_succ]; rfl

/-! ## Rapid bands give smooth orbits -/

/-- The linear map with values `d μ` on the basis. -/
def L (d : Fin 4 → H) : E4 →L[ℝ] H := ∑ μ, ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ) (d μ)

omit [CompleteSpace H] in
theorem sm_apply (μ : Fin 4) (v : H) (x : E4) :
    ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ) v x = x μ • v := rfl

omit [CompleteSpace H] in
theorem L_apply (d : Fin 4 → H) (x : E4) : L d x = ∑ μ, x μ • d μ := by
  rw [L, _root_.sum_apply]; rfl

omit [CompleteSpace H] in
theorem proj_norm (μ : Fin 4) (v : H) : ‖ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ) v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [sm_apply, norm_smul, mul_comm]
  gcongr
  exact PiLp.norm_apply_le x μ

theorem orbit_deriv (u : U.smooth) (x : E4) :
    HasFDerivAt (fun y => U.trans y (u : H)) (L fun μ => U.trans x (U.gen (EuclideanSpace.single μ 1) u)) x := by
  have d0 := ((ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x (u : H) from u.2)
      (by simp)).differentiableAt (x := (0 : E4))).hasFDerivAt
  have s : HasFDerivAt (fun y : E4 => y - x) (ContinuousLinearMap.id ℝ E4) x := (hasFDerivAt_id x).sub_const x
  have d0 : HasFDerivAt (fun x => U.trans x (u : H)) (fderiv ℝ (fun x => U.trans x (u : H)) 0) (x - x) := by
    rwa [sub_self]
  have c := (((U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp x
    (HasFDerivAt.comp (f := fun y : E4 => y - x) x d0 s)
  have q : (fun y => U.trans y (u : H)) = fun y => U.trans x (U.trans (y - x) (u : H)) := by
    funext y; rw [← U.trans_add, add_sub_cancel]
  rw [q]
  refine c.congr_fderiv ?_
  ext y
  rw [L_apply]
  have yy : y = ∑ μ, y μ • (EuclideanSpace.single μ (1 : ℝ) : E4) := by
    ext ν; fin_cases ν <;> simp [Fin.sum_univ_four]
  conv_lhs => rw [yy]
  simp only [map_sum, map_smul]
  rfl

/-- Generators are bounded on bands. -/
theorem gen_bound (j : ℕ) (v : H) (w : U.smooth) (hw : (w : H) = B K j v) (μ) :
    ‖(U.gen (EuclideanSpace.single μ 1) w : H)‖ ≤ (1 + (j : ℝ)) * ‖(w : H)‖ := by
  let β (p : E4) : ℂ := XuGap.sliceSymbol j (lowMomentum p)
  have z (p : E4) (h : (j : ℝ) + 1 < p 0) : β p = 0 := by
    have : ¬ (lowMomentum p).1 ≤ (j : ℝ) + 1 := not_le.mpr h
    simp [β, XuGap.sliceSymbol, this]
  have ww : (w : H) = K.read β (w : H) := by
    have dg := (joint K).resolution.diagonal j j v
    rw [if_pos rfl] at dg
    rw [hw]; exact dg.symm
  have k := K.generator β (β_bdd j) (j + 1) z (w : H) w μ ww
  have bd (p : E4) : ‖(p μ : ℂ) * β p * forwardCone.indicator 1 p‖ ≤ 1 + (j : ℝ) := by
    by_cases c : p ∈ forwardCone
    · by_cases e : p 0 ≤ (j : ℝ) + 1
      · rw [Set.indicator_of_mem c, Pi.one_apply, mul_one, norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (XuGap.slice_unit j _)).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := Band.abs_le_of_cone c μ
        linarith
      · rw [z p (not_le.mp e)]; simp; positivity
    · simp [c]; positivity
  have m : BddSymbol fun p => (p μ : ℂ) * β p * forwardCone.indicator 1 p := by
    refine ⟨.mul (.mul (by fun_prop) (β_bdd j).1) (measurable_one.indicator CalculusLaws.cone_meas), _, bd⟩
  have q : ‖(U.P μ w : H)‖ = ‖(U.gen (EuclideanSpace.single μ 1) w : H)‖ := by
    rw [PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, norm_smul]
    split_ifs <;> simp
  rw [← q, k]
  exact ContinuousLinearMap.le_of_opNorm_le _ (K.bound _ m _ bd) _

theorem smooth_of_rapid (sp : U.SpectrumIn forwardCone) : ∀ n : ℕ, ∀ v ∈ (joint K).resolution.smooth,
    ContDiff ℝ n fun x => U.trans x v := by
  intro n
  induction n with
  | zero => exact fun v _ => contDiff_zero.mpr (U.trans_continuous v)
  | succ n ih =>
    intro v hv
    let w (j : ℕ) : U.smooth := ⟨B K j v, Band.low_le_smooth U sp _ (B_low K j v)⟩
    let g (μ : Fin 4) (j : ℕ) : H := U.gen (EuclideanSpace.single μ 1) (w j)
    have gb (μ j) : ‖g μ j‖ ≤ (1 + (j : ℝ)) * ‖B K j v‖ := gen_bound K j v (w j) rfl μ
    have sm : Summable fun j : ℕ => (1 + (j : ℝ)) * ‖B K j v‖ := by
      obtain ⟨C, hC⟩ := hv 3
      have k : Summable fun j : ℕ => C * (1 / ((j : ℝ) + 1) ^ 2) := by
        refine Summable.mul_left _ ?_
        exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (one_lt_two))
      refine k.of_nonneg_of_le (fun j => by positivity) fun j => ?_
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (hC j)
      change _ = _ * ‖B K j v‖
      ring
    have sg (μ) : Summable (g μ) := sm.of_norm_bounded (gb μ)
    have sw : HasSum (fun j => B K j v) v := by
      have : Summable fun j => B K j v := sm.of_norm_bounded fun j => by
        nlinarith [norm_nonneg (B K j v), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have e := tendsto_nhds_unique this.hasSum.tendsto_sum_nat ((joint K).resolution.exhaustive v)
      have t := this.hasSum
      rwa [e] at t
    let D (μ : Fin 4) : H := ∑' j, g μ j
    have hD (μ) : D μ ∈ (joint K).resolution.smooth := by
      intro p
      obtain ⟨C, hC⟩ := hv (p + 1)
      refine ⟨C, fun j => ?_⟩
      have e : B K j (D μ) = g μ j := by
        have h1 := (sg μ).hasSum.mapL (B K j)
        have h2 (k) : B K j (g μ k) = if k = j then g μ j else 0 := by
          rw [← gen_B K _ j (w k) ⟨B K j (w k), Band.low_le_smooth U sp _ (B_low K j _)⟩ rfl]
          have dg := (joint K).resolution.diagonal j k v
          split_ifs with hk
          · subst hk
            rw [if_pos rfl] at dg
            exact congrArg (fun u : U.smooth => (U.gen _ u : H)) (Subtype.ext dg)
          · rw [if_neg (Ne.symm hk)] at dg
            rw [show (⟨B K j (w k), _⟩ : U.smooth) = 0 from Subtype.ext dg, map_zero]; rfl
        simp only [h2] at h1
        exact h1.unique (hasSum_ite_eq j _)
      change _ * ‖B K j (D μ)‖ ≤ C
      rw [e]
      refine le_trans ?_ (hC j)
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (gb μ j) (by positivity)
    have der (x : E4) : HasFDerivAt (fun y => U.trans y v) (L fun μ => U.trans x (D μ)) x := by
      have k := hasFDerivAt_tsum (𝕜 := ℝ) (u := fun j : ℕ => 4 * ((1 + (j : ℝ)) * ‖B K j v‖)) (sm.mul_left 4)
        (f := fun (j : ℕ) y => U.trans y (w j : H)) (f' := fun (j : ℕ) x => L fun μ => U.trans x (g μ j))
        (fun j x => orbit_deriv (w j) x) (fun j x => by
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ ((1 + (j : ℝ)) * ‖B K j v‖) fun μ _ => ?_).trans (by simp)
          exact (proj_norm μ _).trans (by rw [LinearIsometryEquiv.norm_map]; exact gb μ j))
        (x₀ := 0) (sw.mapL (U.trans 0).toContinuousLinearEquiv.toContinuousLinearMap).summable x
      have q1 : (fun y => ∑' j, U.trans y (w j : H)) = fun y => U.trans y v := funext fun y =>
        (sw.mapL (U.trans y).toContinuousLinearEquiv.toContinuousLinearMap).tsum_eq
      have q2 : ∑' j, L (fun μ => U.trans x (g μ j)) = L fun μ => U.trans x (D μ) := by
        refine HasSum.tsum_eq (hasSum_sum fun μ _ => ?_)
        exact ((sg μ).hasSum.mapL (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap).mapL
          (ContinuousLinearMap.smulRightL ℝ E4 H (EuclideanSpace.proj μ))
      rwa [q1, q2] at k
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (der x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show fderiv ℝ (fun y => U.trans y v) = fun x => L fun μ => U.trans x (D μ) from funext fun x => (der x).fderiv]
    exact ContDiff.sum fun μ _ => (ContinuousLinearMap.contDiff _).comp (ih _ (hD μ))

end GoT.WardProof.SpectrumModel

namespace GoT

open WardProof.SpectrumModel in
theorem WardProof.SpectrumModel (JS : Stmt.JointSpectrum) (ED : Stmt.EnergyDense) : Ward.SpectrumModel := fun T h => by
  obtain ⟨K⟩ := JS T.H T.U h.spectrum
  refine ⟨{ K := K, J := joint K, read := fun _ _ => rfl, measure := fun _ => rfl, smooth := ?_, trans := fun x v => ?_ }⟩
  · refine le_antisymm (fun v hv => ?_) fun v hv => rapid_of_smooth K h.spectrum ED hv
    exact contDiff_infty.mpr fun n => smooth_of_rapid K h.spectrum n v hv
  · rw [← K.trans]
    change K.read (fun p => XuGap.translationWave (XuGap.splitPosition x) (Ward.lowMomentum p)) v = _
    simp only [wave]

end GoT
