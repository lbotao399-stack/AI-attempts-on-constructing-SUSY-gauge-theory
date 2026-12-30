import Recon.Proof.EnergyMono
import Recon.Proof.TowerSmooth
import GoT.Lib.Deriv

/-! # The node `Smeared`

`S h = ∫ h(x) U(x) B U(x)⁻¹ dx` is a continuous linear map from the test functions to the bounded operators. As `U(y) S(h) v = S(h(· - y))
U(y) v`, the orbit of `S h v` is smooth by `translateSmooth`. The derivative at zero gives `(1 + H) S(h)
= S(h) (1 + H) + i S(∂₀h)`, and the energy bounds follow by induction. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory

namespace Recon.Smear

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (B : H →L[ℂ] H)

omit [CompleteSpace H] in
theorem cont (v : H) : Continuous fun x => U.trans x (B (U.trans (-x) v)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have a : Continuous fun y => B (U.trans (-y) v) := B.continuous.comp ((U.trans_continuous v).comp continuous_neg)
  have b := (((a.sub continuous_const).norm).add (((U.trans_continuous (B (U.trans (-x) v))).sub continuous_const).norm)).tendsto x
    (f := fun y => ‖B (U.trans (-y) v) - B (U.trans (-x) v)‖ + ‖U.trans y (B (U.trans (-x) v)) - U.trans x (B (U.trans (-x) v))‖)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (by simpa using b))
  rw [← (U.trans y).norm_map (B (U.trans (-y) v) - B (U.trans (-x) v)), map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

omit [CompleteSpace H] in
theorem bd (x : E4) (v : H) : ‖U.trans x (B (U.trans (-x) v))‖ ≤ ‖B‖ * ‖v‖ := by
  simpa using B.le_opNorm (U.trans (-x) v)

omit [CompleteSpace H] in
theorem int (h : Test) (v : H) : Integrable fun x => h x • U.trans x (B (U.trans (-x) v)) :=
  (h.integrable (μ := volume)).smul_bdd (‖B‖ * ‖v‖) (cont U B v).aestronglyMeasurable (Eventually.of_forall fun x => bd U B x v)

/-- The smeared operator for one test function. -/
def one (h : Test) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, h x • U.trans x (B (U.trans (-x) v))
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (int U B h v) (int U B h w)
      map_smul' := fun c v => by
        simp only [map_smul, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c _ }
    ((∫ x, ‖h x‖) * ‖B‖) fun v => by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [mul_assoc, ← integral_mul_const]
      refine integral_mono (int U B h v).norm (h.integrable.norm.mul_const _) fun x => ?_
      simp only [norm_smul]
      exact mul_le_mul_of_nonneg_left (bd U B x v) (norm_nonneg _)

omit [CompleteSpace H] in
theorem one_apply (h : Test) (v : H) : one U B h v = ∫ x, h x • U.trans x (B (U.trans (-x) v)) := rfl

/-- The smeared operator, as a continuous linear map of the test function. -/
def S : Test →L[ℂ] (H →L[ℂ] H) :=
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (one U B)
    (fun f g => by
      ext v
      simp only [one_apply, ContinuousLinearMap.add_apply, SchwartzMap.add_apply, add_smul]
      exact integral_add (int U B f v) (int U B g v))
    (fun a f => by
      ext v
      simp only [one_apply, ContinuousLinearMap.smul_apply, SchwartzMap.smul_apply, smul_assoc, RingHom.id_apply]
      exact integral_smul a _) (by
      let μ : Measure E4 := volume
      let D : ℝ := 2 ^ μ.integrablePower * ∫ x, (1 + ‖x‖) ^ (-(μ.integrablePower : ℝ)) ∂μ
      have D0 : 0 ≤ D := by positivity
      let s : Finset (ℕ × ℕ) := {(0, 0), (0 + μ.integrablePower, 0)}
      refine ⟨s, D * 2 * ‖B‖, by positivity, fun f => ?_⟩
      have n : 0 ≤ (∫ x, ‖f x‖) * ‖B‖ := mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
      refine (LinearMap.mkContinuous_norm_le _ n _).trans ?_
      have i := SchwartzMap.integral_pow_mul_iteratedFDeriv_le (𝕜 := ℂ) (μ := μ) f 0 0
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at i
      have a (j : ℕ × ℕ) (hj : j ∈ s) : SchwartzMap.seminorm ℂ j.1 j.2 f ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) f :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) hj) f
      have a1 := a (0, 0) (by simp [s])
      have a2 := a (0 + μ.integrablePower, 0) (by simp [s])
      calc _ ≤ D * (s.sup (schwartzSeminormFamily ℂ E4 ℂ) f + s.sup (schwartzSeminormFamily ℂ E4 ℂ) f) * ‖B‖ := by
            refine mul_le_mul_of_nonneg_right (i.trans ?_) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left (add_le_add a1 a2) D0
        _ = _ := by ring)

theorem S_apply (h : Test) (v : H) : S U B h v = ∫ x, h x • U.trans x (B (U.trans (-x) v)) := rfl

theorem weak (h : Test) (u v : H) : ⟪u, S U B h v⟫_ℂ = ∫ x, h x * ⟪U.trans (-x) u, B (U.trans (-x) v)⟫_ℂ := by
  rw [S_apply, ← integral_inner (int U B h v)]
  simp only [inner_smul_right, Move.inner_trans]

theorem trans (h : Test) (y : E4) (v : H) : U.trans y (S U B h v) = S U B (Deriv.tr y h) (U.trans y v) := by
  have c := (U.trans y).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (int U B h v)
  refine Eq.trans c.symm (Eq.trans ?_ (integral_add_right_eq_self (μ := (volume : Measure E4)) _ y))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change U.trans y (h x • U.trans x (B (U.trans (-x) v))) = h (x + y - y) • U.trans (x + y) (B (U.trans (-(x + y)) (U.trans y v)))
  rw [map_smul, ← U.trans_add, ← U.trans_add, add_sub_cancel_right, add_comm y x, neg_add_rev, neg_add_cancel_comm]

/-- The smeared operator depends smoothly on a translation of the test function, in the operator norm. -/
theorem smooth_tr (h : Test) : ContDiff ℝ ∞ fun y => S U B (Deriv.tr y h) := by
  let e : (Fin 1 → E4) ≃L[ℝ] E4 := ContinuousLinearEquiv.funUnique (Fin 1) ℝ E4
  have k := translateSmooth (H →L[ℂ] H) 1 ((S U B).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e h)
  exact k

theorem mem (h : Test) {v : H} (hv : v ∈ U.smooth) : S U B h v ∈ U.smooth := by
  change ContDiff ℝ ∞ fun y => U.trans y (S U B h v)
  simp only [trans]
  let R : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  exact (R.contDiff.comp (smooth_tr U B h)).clm_apply (show ContDiff ℝ ∞ fun y => U.trans y v from hv)

/-- The smeared operator on smooth vectors. -/
def T : Test →ₗ[ℂ] Module.End ℂ U.smooth where
  toFun h :=
    { toFun := fun v => ⟨S U B h v, mem U B h v.2⟩
      map_add' := fun v w => Subtype.ext (map_add (S U B h) (v : H) w)
      map_smul' := fun c v => Subtype.ext (map_smul (S U B h) c (v : H)) }
  map_add' f g := LinearMap.ext fun v => Subtype.ext (by change S U B (f + g) v = S U B f v + S U B g v; simp)
  map_smul' c f := LinearMap.ext fun v => Subtype.ext (by change S U B (c • f) v = c • S U B f v; simp)

omit [CompleteSpace H] in
theorem orbit (v : U.smooth) (e : E4) : HasDerivAt (fun r : ℝ => U.trans (r • e) (v : H)) (U.gen e v : H) 0 := by
  have d := Energy.gen_hasFDerivAt U v
  rw [← zero_smul ℝ e] at d
  have a : HasDerivAt (fun r : ℝ => r • e) e 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  refine (d.comp_hasDerivAt (0 : ℝ) a).congr_deriv ?_
  rw [zero_smul]; rfl

/-- The commutator with a generator. -/
theorem gen_T (h : Test) (e : E4) (v : U.smooth) : U.gen e (T U B h v) = T U B h (U.gen e v) - T U B (∂_{e} h) v := by
  refine Subtype.ext ?_
  obtain ⟨s, C, -, b⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) ((normSeminorm ℂ (H →L[ℂ] H)).comp (S U B).toLinearMap)
    (continuous_norm.comp (S U B).continuous)
  have a := Deriv.hasDerivAt_tr (S U B).toLinearMap s C (fun f => Seminorm.le_def.mp b f) h e
  let R : (H →L[ℂ] H) →L[ℝ] (H →L[ℝ] H) := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  have d := (R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) a).clm_apply (orbit U v e)
  have q : (fun r : ℝ => U.trans (r • e) (T U B h v : H)) = fun r => (R (S U B (Deriv.tr (r • e) h))) (U.trans (r • e) (v : H)) :=
    funext fun r => trans U B h _ _
  have o := orbit U (T U B h v) e
  rw [q] at o
  refine (o.unique d).trans ?_
  simp only [Function.comp_apply, zero_smul, Deriv.tr_zero, Move.trans_zero, map_neg]
  change -(S U B (∂_{e} h) v) + S U B h (U.gen e v : H) = S U B h (U.gen e v : H) - S U B (∂_{e} h) v
  abel

/-- `i ∂₀ h`. -/
def D : Test →L[ℂ] Test := I • SchwartzMap.pderivCLM ℂ (EuclideanSpace.single 0 (1 : ℝ))

theorem step (h : Test) (v : U.smooth) : (1 + U.P 0) (T U B h v) = T U B h ((1 + U.P 0) v) + T U B (D h) v := by
  have p (w : U.smooth) : U.P 0 w = (-I) • U.gen (EuclideanSpace.single 0 1) w := by simp [PoincareRep.P]
  have q : D h = I • ∂_{(EuclideanSpace.single 0 (1 : ℝ) : E4)} h := rfl
  rw [LinearMap.add_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.one_apply, p, p, gen_T, q, map_smul, LinearMap.smul_apply, map_add,
    map_smul, smul_sub, neg_smul, neg_smul, sub_neg_eq_add, add_assoc]

variable (sp : U.SpectrumIn forwardCone)

include sp in
theorem bound (k : ℕ) : ∃ q : Seminorm ℂ Test, Continuous q ∧ ∀ h v, ‖(U.energy k (T U B h v) : H)‖ ≤ q h * ‖(U.energy k v : H)‖ := by
  induction k with
  | zero =>
    refine ⟨(normSeminorm ℂ (H →L[ℂ] H)).comp (S U B).toLinearMap, continuous_norm.comp (S U B).continuous, fun h v => ?_⟩
    simpa [PoincareRep.energy] using (S U B h).le_opNorm (v : H)
  | succ k ih =>
    obtain ⟨q, cq, hq⟩ := ih
    refine ⟨q + q.comp D.toLinearMap, cq.add (cq.comp D.continuous), fun h v => ?_⟩
    have e (w : U.smooth) : U.energy (k + 1) w = U.energy k ((1 + U.P 0) w) := by rw [PoincareRep.energy, pow_succ, Module.End.mul_apply]; rfl
    have m : ‖(U.energy k v : H)‖ ≤ ‖(U.energy (k + 1) v : H)‖ := energy_le U sp k (k + 1) k.le_succ v
    rw [e, step, map_add, Submodule.coe_add]
    refine (norm_add_le _ _).trans ?_
    have a := hq h ((1 + U.P 0) v)
    rw [← e] at a
    calc _ ≤ q h * ‖(U.energy (k + 1) v : H)‖ + q (D h) * ‖(U.energy (k + 1) v : H)‖ :=
          add_le_add a ((hq (D h) v).trans (mul_le_mul_of_nonneg_left m (apply_nonneg _ _)))
      _ = (q h + q (D h)) * ‖(U.energy (k + 1) v : H)‖ := by ring

end Recon.Smear

namespace Recon

/-- **The node `Smeared`.** -/
theorem smeared : Smeared := by
  intro H _ _ _ U sp B
  refine ⟨Smear.T U B, fun h u v => Smear.weak U B h u v, fun k => ?_⟩
  obtain ⟨q, cq, hq⟩ := Smear.bound U B sp k
  obtain ⟨s, C, -, b⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) q cq
  exact ⟨C, s, fun h v => (hq h v).trans (mul_le_mul_of_nonneg_right (Seminorm.le_def.mp b h) (norm_nonneg _))⟩

example : Smeared := smeared

end Recon
