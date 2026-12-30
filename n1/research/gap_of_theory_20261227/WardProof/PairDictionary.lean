import WardDag.PairDictionary
import WardLib.ModelPinned
import WardLib.ModelKin
import GoT.Stmt.PointBlocks
import GoT.Stmt.EnergyDense
import GoT.Proof.PointBlocks
import GoT.Proof.CalculusLaws

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardProof.PairDictionary
open GoT Ward Proof
variable {T : Theory} (M : Model T)

/-! ## Cuts and energy powers -/

theorem jcut (E : ℝ) : M.J.cut E = M.K.read ({p : E4 | p 0 ≤ E}.indicator 1) := by
  rw [XuGap.JointSpectrum.cut, M.read _ (XuGap.energySymbol_bounded E)]
  refine congrArg M.K.read (funext fun p => ?_)
  by_cases h : p 0 ≤ E
  · have : (lowMomentum p).1 ≤ E := h
    simp [XuGap.energySymbol, this, h]
  · have : ¬ (lowMomentum p).1 ≤ E := h
    simp [XuGap.energySymbol, this, h]

theorem jself {E : ℝ} {v : T.H} : v ∈ T.U.low E ↔ M.J.cut E v = v := by
  rw [jcut]; exact M.K.low E v

theorem jmem (E : ℝ) (v : T.H) : M.J.cut E v ∈ T.U.low E := by
  rw [jself M]; exact congrArg (fun A : T.H →L[ℂ] T.H => A v) (M.J.larger E E le_rfl)

theorem cut_eq (E : ℝ) : T.U.cut E = M.J.cut E := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [← (jself M).mp (PointBlocks.cut_mem T.U E v), ← (M.J.cut_band E).hermitian, ← PointBlocks.cut_symm,
    PointBlocks.cut_self T.U (jmem M E w), (M.J.cut_band E).hermitian]

def up (v : T.U.smooth) : M.J.resolution.smooth := ⟨v, M.smooth.symm ▸ v.2⟩
def low (v : M.J.resolution.smooth) : T.U.smooth := ⟨v, M.smooth ▸ v.2⟩

theorem axis0 {E : ℝ} (w : T.U.smooth) (hw : (w : T.H) ∈ T.U.low E) :
    M.J.axisMoment 0 E w = (T.U.P 0 w : T.H) := by
  have g := M.K.generator _ (CalculusLaws.ind_bdd E) E (fun p hp => by simp [hp]) (w : T.H) w 0 ((M.K.low E w).mp hw).symm
  rw [g, XuGap.JointSpectrum.axisMoment, M.read _ (XuGap.momentum_bounded _ _)]
  congr 2; funext p
  have n : ‖(lowMomentum p).2‖ ^ 2 = spaceSq p := by
    rw [lowMomentum, norm_neg, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [XuGap.splitPosition, spaceSq]
  have c : (‖(lowMomentum p).2‖ ≤ (lowMomentum p).1) ↔ p ∈ forwardCone := by
    change _ ≤ p 0 ↔ 0 ≤ p 0 ∧ spaceSq p ≤ p 0 ^ 2
    rw [← n]
    exact ⟨fun h => ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩,
      fun h => le_of_sq_le_sq h.2 h.1⟩
  have q : (lowMomentum p).1 = p 0 := rfl
  have k : XuGap.component 0 (lowMomentum p) = p 0 := (WardLib.ModelKin.comp p 0).trans (if_pos rfl)
  change (if ‖(lowMomentum p).2‖ ≤ (lowMomentum p).1 ∧ p 0 ≤ E then ((XuGap.component 0 (lowMomentum p) : ℝ) : ℂ) else 0) = _
  rw [k]
  by_cases a : p ∈ forwardCone
  · by_cases b : p 0 ≤ E
    · rw [if_pos ⟨c.mpr a, b⟩]; simp [a, b]
    · rw [if_neg fun h => b h.2]; simp [b]
  · rw [if_neg fun h => a (c.mp h.1)]; simp [a]

theorem power {E : ℝ} (hE : 0 < E) (N : ℕ) (w : T.U.smooth) (hw : (w : T.H) ∈ T.U.low E) :
    M.J.powerCut N E w = (T.U.energy N w : T.H) := by
  induction N with
  | zero => simpa [PoincareRep.energy, XuGap.JointSpectrum.powerCut] using (jself M).mp hw
  | succ N ih =>
    have m : (T.U.energy N w : T.H) ∈ T.U.low E := by
      rw [jself M, ← ih, ← ContinuousLinearMap.mul_apply, (M.J.power_family N).left hE le_rfl]
    have e : T.U.energy (N + 1) w = (1 + T.U.P 0) (T.U.energy N w) := by
      rw [PoincareRep.energy, pow_succ']; rfl
    rw [XuGap.JointSpectrum.powerCut, ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.add_apply,
      (jself M).mp m, axis0 M _ m, e]
    rfl

theorem power_symm (N : ℕ) {E : ℝ} (v w : T.H) :
    ⟪M.J.powerCut N E v, w⟫_ℂ = ⟪v, M.J.powerCut N E w⟫_ℂ := by
  induction N generalizing v w with
  | zero => exact ((M.J.cut_band E).hermitian v w)
  | succ N ih =>
    have c : Commute (M.J.cut E + M.J.axisMoment 0 E) (M.J.powerCut N E) := by
      clear ih
      have a : Commute (M.J.cut E + M.J.axisMoment 0 E) (M.J.cut E) :=
        (Commute.refl _).add_left (M.J.cut_comm (XuGap.momentum_bounded _ _) _)
      induction N with
      | zero => exact a
      | succ N ih => exact (Commute.refl _).mul_right ih
    have s (v w : T.H) : ⟪(M.J.cut E + M.J.axisMoment 0 E) v, w⟫_ℂ = ⟪v, (M.J.cut E + M.J.axisMoment 0 E) w⟫_ℂ := by
      simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right]
      rw [(M.J.cut_band E).hermitian, M.J.axis_inner]
    change ⟪((M.J.cut E + M.J.axisMoment 0 E) * M.J.powerCut N E) v, w⟫_ℂ =
      ⟪v, ((M.J.cut E + M.J.axisMoment 0 E) * M.J.powerCut N E) w⟫_ℂ
    conv_lhs => rw [c.eq]
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih, s]

theorem restore (N : ℕ) (R : T.H →L[ℂ] T.H) {E : ℝ} (hE : 0 < E) (v w : T.U.smooth)
    (hv : (v : T.H) ∈ T.U.low E) (hw : (w : T.H) ∈ T.U.low E) :
    ⟪(v : T.H), M.J.restore N R E w⟫_ℂ = ⟪(T.U.energy N v : T.H), R (T.U.energy N w : T.H)⟫_ℂ := by
  rw [M.J.restore_eq, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← power_symm,
    power M hE N v hv, power M hE N w hw]

/-! ## Short bumps -/

/-- The bumps of upstream's `pointApprox`. -/
def β {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : Test :=
  XuGap.spacetimeBump (XuGap.shortBump (mul_pos (inv_pos.mpr XuGap.physicalUnit.property.1) hρ) n)

theorem β_compact {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : HasCompactSupport ⇑(β hρ n) := XuGap.spacetimeBump_compact _

/-- The bumps at `X`. -/
def γ {ρ : ℝ} (hρ : 0 < ρ) (X : E4) (n : ℕ) : Test :=
  XuGap.compactSchwartz (f := fun y => β hρ n (y - X)) ((β hρ n).smooth'.comp (contDiff_id.sub contDiff_const))
    ((β_compact hρ n).comp_homeomorph (Homeomorph.subRight X))

theorem γ_apply {ρ : ℝ} (hρ : 0 < ρ) (X : E4) (n : ℕ) (y : E4) : γ hρ X n y = β hρ n (y - X) := rfl

theorem γ_zero {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : γ hρ 0 n = β hρ n := by
  ext y; rw [γ_apply, sub_zero]

theorem γ_shrinks {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (X : E4) : ShrinksTo X (γ hρ X) := by
  intro n
  let b := XuGap.shortBump (mul_pos (inv_pos.mpr XuGap.physicalUnit.property.1) hρ) n
  have v (y : E4) : γ hρ X n y = ((b.normed volume (y - X) : ℝ) : ℂ) := rfl
  refine ⟨fun y => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [v, ofReal_re]; exact b.nonneg_normed _
  · rw [v, ofReal_im]
  · simp_rw [v]
    rw [integral_complex_ofReal, integral_sub_right_eq_self (fun y => b.normed volume y) X, b.integral_normed]; rfl
  · refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    have : y - X ∈ Function.support (b.normed volume) := fun e => hy (by rw [v, e]; rfl)
    rw [b.support_normed_eq, mem_ball_zero_iff] at this
    rw [mem_closedBall_iff_norm]
    refine this.le.trans ?_
    change (1 : ℝ)⁻¹ * ρ * (1 / ((n : ℝ) + 1)) ≤ _
    rw [inv_one, one_mul]
    exact mul_le_of_le_one_left (by positivity) h1

/-! ## The point field -/

theorem part_sum (V : T.L) : part T false V + part T true V = V := by
  simp only [part, Bool.false_eq_true, if_false, if_true]; module

theorem ext_apply (V : T.L) (z : ℂ) (f : Test) (u : T.U.smooth) :
    ext T (V, z) f u = T.field V f u + (z * ∫ x, f x) • u := by
  simp [GoT.Ward.ext, SchwartzMap.integralCLM_apply, smul_smul, mul_comm]

theorem cut_cut (E : ℝ) (v : T.H) : M.J.cut E (M.J.cut E v) = M.J.cut E v := (jself M).mp (jmem M E v)

theorem pt (PB : Stmt.PointBlocks) (h : Core T) (V : T.L) (z : ℂ) {E : ℝ} (hE : 0 < E) :
    M.C.full (lab T V z) E = T.block E V + z • M.J.cut E := by
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
  have c1 : 0 < (1 : ℝ) := one_pos
  let v' : M.J.resolution.smooth := (M.J.input E).includeBand v
  let w' : M.J.resolution.smooth := (M.J.input E).includeBand w
  have hv : ((low M v' : T.U.smooth) : T.H) = M.J.cut E v := rfl
  have hw : ((low M w' : T.U.smooth) : T.H) = M.J.cut E w := rfl
  have one (p : Bool) : Tendsto (fun n => ⟪(M.J.cut E v : T.H),
      ext T (part T p V, if p then 0 else z) (β c1 n) (low M w')⟫_ℂ) atTop
      (𝓝 ⟪v, M.C.part p E (lab T V z) w⟫_ℂ) := by
    have a := (M.Z.pointApprox (M.C.label p (lab T V z)) XuGap.physicalUnit c1).real_limit
      (M.Z.point_entry XuGap.physicalUnit (M.C.label p (lab T V z))).coherent hE
    have b := ((ContinuousLinearMap.apply ℂ T.H w).continuous.tendsto _).comp a
    have c := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) b
    have q : M.Z.pointSlice (M.C.label p (lab T V z)) XuGap.physicalUnit E = M.C.part p E (lab T V z) := by
      change XuGap.originOp _ (E * (1 : ℝ)) = XuGap.originOp _ E
      rw [mul_one]
    rw [q] at c
    refine c.congr fun n => ?_
    change ⟪v, (M.Z.fields.smear (M.C.label p (lab T V z)) (β c1 n)).corner XuGap.physicalUnit E w⟫_ℂ = _
    rw [XuGap.CoreField.corner_value, M.label]
    have u1 : E * (XuGap.physicalUnit : ℝ) = E := mul_one E
    rw [u1, ← WardLib.ModelPinned.smear_pinned M p V z _ (β_compact c1 n) w' (low M w') rfl]
    rfl
  have s := (one false).add (one true)
  have L : ⟪v, M.C.full (lab T V z) E w⟫_ℂ =
      ⟪v, M.C.part false E (lab T V z) w⟫_ℂ + ⟪v, M.C.part true E (lab T V z) w⟫_ℂ := by
    rw [M.C.split, ContinuousLinearMap.add_apply, inner_add_right]
  rw [L]
  refine tendsto_nhds_unique s ?_
  have B := ((PB T h).1 V E hE.le).1
  have r : ⟪v, (T.block E V + z • M.J.cut E) w⟫_ℂ =
      ⟪M.J.cut E v, T.block E V (M.J.cut E w)⟫_ℂ + z * ⟪M.J.cut E v, M.J.cut E w⟫_ℂ := by
    rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply, inner_smul_right,
      PointBlocks.sandwich B.1, cut_eq M, ← (M.J.cut_band E).hermitian, (M.J.cut_band E).hermitian v (M.J.cut E w),
      cut_cut]
  rw [r]
  have t := shrink_lim ((funext (γ_zero c1) : γ c1 0 = β c1) ▸ γ_shrinks c1 le_rfl 0 : ShrinksTo 0 (β c1))
    (PointBlocks.el_cont (T.block E V) (M.J.cut E v) (M.J.cut E w))
  rw [PointBlocks.el_zero] at t
  refine (t.add_const (z * ⟪M.J.cut E v, M.J.cut E w⟫_ℂ)).congr fun n => ?_
  have k := B.2 (β c1 n) (low M w') (low M v') (jmem M E w) (jmem M E v)
  have i1 : ∫ x, β c1 n x = 1 := by
    have := (γ_shrinks c1 le_rfl 0 n).2.1
    rwa [γ_zero] at this
  rw [hv, hw] at k
  refine (congrArg (· + _) k.symm).trans ?_
  rw [ext_apply, ext_apply, i1]
  simp only [Bool.false_eq_true, if_false, if_true, zero_mul, zero_smul, add_zero, mul_one]
  rw [← inner_add_right]
  conv_lhs => rw [← part_sum V]
  simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right, hw]
  ring

/-! ## Two points -/

/-- Upstream's placed bump is our field at the translated bump. -/
theorem placed (h : Core T) (p : Bool) (V : T.L) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (x : XuGap.Spatial)
    (w : M.J.resolution.smooth) :
    ((((M.Z.fields.smear (p, lab T V 0) (β hρ n)).placed XuGap.physicalUnit x).act w : M.J.resolution.smooth) : T.H) =
      T.field (part T p V) (γ hρ (XuGap.spaceVector x) n) (low M w) := by
  let Y : E4 := (XuGap.physicalUnit : ℝ)⁻¹ • XuGap.spaceVector x
  have hY : Y = XuGap.spaceVector x := by change (1 : ℝ)⁻¹ • _ = _; rw [inv_one, one_smul]
  let w' : M.J.resolution.smooth := M.J.translate (-Y) w
  have e0 : (((M.Z.fields.smear (p, lab T V 0) (β hρ n)).placed XuGap.physicalUnit x).act w : T.H) =
      M.J.U (XuGap.splitPosition Y) ((M.Z.fields.smear (p, lab T V 0) (β hρ n)).act w' : T.H) := rfl
  rw [e0, M.trans, WardLib.ModelPinned.smear_pinned M p V 0 _ (β_compact hρ n) w' (low M w') rfl, ext_apply]
  have z : ((if p then 0 else 0 : ℂ) * ∫ x, β hρ n x) = 0 := by simp
  rw [z, zero_smul, add_zero, h.field_trans _ Y (β hρ n) (γ hρ (XuGap.spaceVector x) n)
    (fun y => by rw [γ_apply, hY, add_sub_cancel_right])]
  congr 2
  refine Subtype.ext ?_
  change T.U.trans Y (M.J.U (XuGap.splitPosition (-Y)) w) = (w : T.H)
  rw [M.trans, ← M.trans, ← M.trans]
  have := M.J.translate_back (-Y) w
  rw [neg_neg] at this
  exact congrArg Subtype.val this

theorem two (h : Core T) {x y : XuGap.Spatial} {ρ : ℝ} (hρ : 0 < ρ) (hs : 12 * ρ < ‖y - x‖) (V W : T.L)
    {E : ℝ} (v w : T.U.smooth) (hv : (v : T.H) ∈ T.U.low E) (hw : (w : T.H) ∈ T.U.low E) :
    Tendsto (fun j => ⟪(v : T.H), (T.field V (γ hρ (XuGap.spaceVector x) j)
      (T.field W (γ hρ (XuGap.spaceVector y) j) w) : T.H)⟫_ℂ) atTop
      (𝓝 ⟪(v : T.H), M.J.atPair XuGap.physicalUnit x y (M.C.scaledPoint XuGap.physicalUnit (lab T V 0))
        (M.C.scaledPoint XuGap.physicalUnit (lab T W 0)) E w⟫_ℂ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hs' : 6 * (ρ + b.rOut) < ‖y - x‖ := by change 6 * (ρ + ρ) < _; linarith
  let D (p : Bool) (V : T.L) := M.Z.pointSlice (p, lab T V 0) XuGap.physicalUnit
  let A (p : Bool) (V : T.L) := M.Z.pointApprox (p, lab T V 0) XuGap.physicalUnit hρ
  have su (p q) := (A p V).summable (A q W) hs'
  have dec (x : XuGap.Spatial) (V : T.L) : M.J.atSite XuGap.physicalUnit x (M.C.scaledPoint XuGap.physicalUnit (lab T V 0)) =
      M.J.atSite XuGap.physicalUnit x (D false V) + M.J.atSite XuGap.physicalUnit x (D true V) := by
    have := M.C.site_parts XuGap.physicalUnit x (lab T V 0)
    rw [M.label, M.label] at this
    exact this
  have r0 := (su false false).add_right (su false true)
  have r1 := (su true false).add_right (su true true)
  have e : M.J.atPair XuGap.physicalUnit x y (M.C.scaledPoint XuGap.physicalUnit (lab T V 0))
      (M.C.scaledPoint XuGap.physicalUnit (lab T W 0)) =
      (M.J.atPair XuGap.physicalUnit x y (D false V) (D false W) + M.J.atPair XuGap.physicalUnit x y (D false V) (D true W)) +
      (M.J.atPair XuGap.physicalUnit x y (D true V) (D false W) + M.J.atPair XuGap.physicalUnit x y (D true V) (D true W)) := by
    rw [XuGap.JointSpectrum.atPair, dec, dec, (r0.1.add_left r1.1).2, r0.2, r1.2]; rfl
  have one (p q : Bool) : Tendsto (fun j => ⟪(v : T.H), (T.field (part T p V) (γ hρ (XuGap.spaceVector x) j)
      (T.field (part T q W) (γ hρ (XuGap.spaceVector y) j) w) : T.H)⟫_ℂ) atTop
      (𝓝 ⟪(v : T.H), M.J.atPair XuGap.physicalUnit x y (D p V) (D q W) E w⟫_ℂ) := by
    have a := (A p V).pair_limit (A q W) hs' E
    have k := (tendsto_const_nhds (x := (v : T.H))).inner (𝕜 := ℂ)
      (((ContinuousLinearMap.apply ℂ T.H (w : T.H)).continuous.tendsto _).comp a)
    refine k.congr fun n => ?_
    let P := (M.Z.fields.smear (p, lab T V 0) (β hρ n)).placed XuGap.physicalUnit x
    let Q := (M.Z.fields.smear (q, lab T W 0) (β hρ n)).placed XuGap.physicalUnit y
    change ⟪(v : T.H), (P.product Q).corner XuGap.physicalUnit E w⟫_ℂ = _
    have u1 : E * (XuGap.physicalUnit : ℝ) = E := mul_one E
    have iv : (M.J.input E).includeBand (v : T.H) = up M v := Subtype.ext ((jself M).mp hv)
    have iw : (M.J.input E).includeBand (w : T.H) = up M w := Subtype.ext ((jself M).mp hw)
    rw [XuGap.CoreField.corner_value, u1, iv, iw]
    change ⟪(v : T.H), (P.act (Q.act (up M w)) : T.H)⟫_ℂ = _
    rw [placed M h p V hρ n x]
    have : low M (Q.act (up M w)) = T.field (part T q W) (γ hρ (XuGap.spaceVector y) n) w :=
      Subtype.ext (placed M h q W hρ n y (up M w))
    rw [this]
  rw [e]
  have lim := ((one false false).add (one false true)).add ((one true false).add (one true true))
  simp only [Pi.add_apply, ContinuousLinearMap.add_apply, inner_add_right]
  refine lim.congr fun j => ?_
  conv_rhs => rw [← part_sum V, ← part_sum W]
  simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
  ring

end GoT.WardProof.PairDictionary

open GoT Ward WardProof.PairDictionary in
theorem GoT.WardProof.PairDictionary : GoT.Stmt.PointBlocks → GoT.Stmt.EnergyDense → GoT.Ward.PairDictionary := by
  intro PB _ T h M
  refine ⟨fun x y hxy r hr => ?_, fun V z E hE => pt M PB h V z hE, fun V => ?_, fun N R E hE v w hv hw =>
    restore M N R hE v w hv hw⟩
  · have d : 0 < ‖r • y - r • x‖ := by
      rw [← smul_sub, norm_pos_iff]; exact smul_ne_zero hr.ne' (sub_ne_zero.mpr hxy.symm)
    let ρ : ℝ := min 1 (‖r • y - r • x‖ / 16)
    have hρ : 0 < ρ := lt_min one_pos (by positivity)
    have hs : 12 * ρ < ‖r • y - r • x‖ := by
      have : ρ ≤ ‖r • y - r • x‖ / 16 := min_le_right _ _
      linarith
    refine ⟨γ hρ (XuGap.spaceVector (r • x)), γ hρ (XuGap.spaceVector (r • y)), ?_, ?_, fun V W E _ v w hv hw => ?_⟩
    · rw [← map_smul]; exact γ_shrinks hρ (min_le_left _ _) _
    · rw [← map_smul]; exact γ_shrinks hρ (min_le_left _ _) _
    · exact two M h hρ hs V W v w hv hw
  · obtain ⟨N, O, e⟩ := M.C.local_kernel (lab T V 0)
    refine ⟨N, O, fun E hE => ?_⟩
    rw [e E hE, pt M PB h V 0 hE, zero_smul, add_zero]
