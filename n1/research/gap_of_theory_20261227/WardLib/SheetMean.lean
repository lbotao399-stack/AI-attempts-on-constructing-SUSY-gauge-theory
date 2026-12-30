import WardDag.Model
import WardDag.MeanWardLimit
import WardDag.Dictionary
import GoT.Stmt.RotationCovariance
import WardLib.ModelCharges
import WardLib.LabRot
import WardLib.SheetTests
import WardLib.SheetRay
import GoT.Proof.LabelAlgebra
import GoT.Proof.FieldTranslation
noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology

/-! Fields `mean` and `coeff` of `AngularSheet` (T10): the averaged Ward limit, turned from `e₀` to all `u`. -/
namespace GoT.WardLib.SheetMean
open GoT Ward ModelCharges ModelLabels SheetTests
open GoT.WardLib.LabRot (inl inl_apply lab_split)

variable {T : Theory}

/-! ### Limits -/
def probe (ℓ : Lab T →ₗ[ℂ] ℂ) : T.Probe where
  lam := ℓ (lab T 0 1)
  ev := ℓ ∘ₗ inl T
  unit V c hc := by
    have : lab T V (-c) = 0 := LabRot.lab_eq_zero.mpr fun f => by rw [hc, neg_neg]
    rw [lab_split] at this
    have k := congrArg ℓ this
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at k
    change ℓ (inl T V) = _
    linear_combination k

theorem probe_on (ℓ : Lab T →ₗ[ℂ] ℂ) (z V) : (probe ℓ).on z V = ℓ (lab T V z) := by
  rw [lab_split, map_add, map_smul, smul_eq_mul, Theory.Probe.on, add_comm, mul_comm]; rfl

theorem small_limit {Z : ℝ → T.L} (e : T.Small (fun _ _ => 0) fun s _ => Z s) (ℓ : Lab T →ₗ[ℂ] ℂ) :
    Tendsto (fun t => ℓ (lab T (Z (Real.exp (-t))) 0)) atTop (𝓝 0) := by
  obtain ⟨C, δ, r, d0, r0, H⟩ := e (probe ℓ)
  have a : Tendsto (fun t => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have b : Tendsto (fun t => C * Real.exp (-t) ^ δ) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 δ (Or.inr d0.le)).tendsto.comp a).const_mul C
    rwa [Real.zero_rpow d0.ne', mul_zero] at this
  refine squeeze_zero_norm' ?_ b
  filter_upwards [a.eventually (ge_mem_nhds r0)] with t ht
  rw [← probe_on]
  exact H _ (Real.exp_pos _) ht (EuclideanSpace.single 0 1) (by simp)

/-! ### Constants -/
/-- the coefficients of `∂_{ij}` -/
def ee (i j : Fin 2) (μ : Fin 4) : ℂ := ∑ β', ∑ β, (eps i β' * eps j β) * tm μ β β'
/-- the labels `a_{ij}` with `bar 1 a_{ij} = ∂_{ij} φb` -/
def ai (T : Theory) (i j : Fin 2) : Lab T := ∑ μ, (-(qq T * T.a / 2) * ee i j μ) • lab T (T.abar μ) 0

theorem inl_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → T.L) : lab T (∑ i ∈ s, c i • f i) 0 = ∑ i ∈ s, c i • lab T (f i) 0 := by
  simp only [← inl_apply, map_sum, map_smul]

theorem q_unit (M : Model T) (j) : M.F.rightHook.q (XuGap.spinUnit j) = M.F.bar j := by
  fin_cases j <;> simp [XuGap.HookFrame.q, XuGap.spinEval, XuGap.spinUnit, XuGap.PointMultiplet.rightHook]
theorem p_unit (M : Model T) (i j) : M.F.rightHook.p i (XuGap.spinUnit j) = M.F.deriv i j := by
  fin_cases j <;> simp [XuGap.HookFrame.p, XuGap.spinEval, XuGap.spinUnit, XuGap.PointMultiplet.rightHook]
theorem ql_unit (M : Model T) (j) : M.F.leftHook.q (XuGap.spinUnit j) = M.F.Q j := by
  fin_cases j <;> simp [XuGap.HookFrame.q, XuGap.spinEval, XuGap.spinUnit, XuGap.PointMultiplet.leftHook]

theorem deriv_lab (h : Core T) (M : Model T) (i j) (V z) : M.F.deriv i j (lab T V z) = ∑ μ, (-I * ee i j μ) • lab T (T.der μ V) 0 := by
  have e : Ud T i j V = ∑ μ, (-I * ee i j μ) • T.der μ V := by
    simp only [Ud, ee, LinearMap.sum_apply, LinearMap.smul_apply, Fin.sum_univ_two, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by simp only [smul_smul, ← add_smul, LinearMap.smul_apply]; congr 1; ring
  rw [← inl_sum, ← e]
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← M.F.mixed, bar_lab M h, Q_lab M h, bar_lab M h, Q_lab M h, lab_add, add_zero, derivative (GoT.Proof.LabelAlgebra GoT.Proof.FieldTranslation) h _ (qq_sq h),
    lab_smul, mul_zero]

theorem ai_eq (i j) : ai T i j = lab T (-(qq T * T.a / 2) • ∑ β', ∑ β, (eps i β' * eps j β) • T.bi T.abar β β') 0 := by
  rw [ai, ← inl_sum]
  congr 1
  simp only [ee, Theory.bi, Fin.sum_univ_two, Fin.sum_univ_four]
  module

theorem ray (h : Core T) (M : Model T) : M.F.rayCurrent (XuGap.spinUnit 0) = ai T 0 0 := (SheetRay.ray0' h M).trans (ai_eq 0 0).symm

/-! ### The limit at `e₀` -/
theorem limit {hT : Core T} (MW : Ward.MeanWardLimit) {M : Model T} {Fr : Frame M} {Hk : Hook M} (w : Words Fr Hk)
    (i j : Fin 2) (ℓ : Lab T →ₗ[ℂ] ℂ) :
    Tendsto (fun t => ℓ (M.F.deriv i j (w.Φ.localSum () t) - M.F.bar 1 (w.X.mean.coeff t (ai T i j)))) atTop (𝓝 0) := by
  have k := tendsto_finset_sum Finset.univ fun μ (_ : μ ∈ Finset.univ) =>
    (small_limit (MW T hT w.n w.m w.S w.c w.D w.hn w.hm w.mean μ) ℓ).const_mul (I * ee i j μ)
  simp only [mul_zero, Finset.sum_const_zero] at k
  refine k.congr' ?_
  filter_upwards [w.word, w.coeff] with t a b
  rw [a, deriv_lab hT, ai, map_sum, map_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, map_smul, b, bar_lab M hT, (bars _ _).1, ← smul_eq_mul, ← map_smul]
  congr 1
  simp only [lab_smul, lab_sub, mul_zero, sub_zero]
  congr 1
  have q := qq_sq hT
  have : -(qq T * T.a / 2) * ee i j μ * qq T = -I * ee i j μ := by linear_combination (-ee i j μ / 2) * q
  rw [smul_smul, this]
  module

/-! ### Turning -/
section turn
variable {M : Model T} (Fr : Frame M)
/-- the derivative along `(w, z)` -/
def P (M : Model T) (w z : XuGap.WeylPair) : Module.End ℂ (Lab T) := ∑ i, w i • M.F.rightHook.p i z

theorem P_two (w z v) : M.F.rightHook.q z (M.F.leftHook.q w v) + M.F.leftHook.q w (M.F.rightHook.q z v) = (2 : ℂ) • P M w z v := by
  have e : ∀ x, M.F.leftHook.q w x = ∑ i, w i • M.F.rightHook.Q i x := fun x => by
    simp [XuGap.HookFrame.q, XuGap.spinEval, XuGap.PointMultiplet.leftHook, XuGap.PointMultiplet.rightHook]
  simp only [e, P, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, M.F.rightHook.polar_bracket, smul_comm]

theorem act_P (g : SL2) (w z v) : Fr.R.act g (P M w z v) =
    P M (Fr.B.matrix g w) (XuGap.dottedMap (Fr.B.matrix g) z) (Fr.R.act g v) := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← P_two, ← map_smul, ← P_two, map_add, Fr.R.right, Fr.R.left, Fr.R.left, Fr.R.right]

theorem act_inv (g : SL2) (v) : Fr.R.act g⁻¹ (Fr.R.act g v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
end turn

/-- the averaged coefficients stay in a space of finite dimension -/
theorem coeff_mem {hT : Core T} {M : Model T} {Fr : Frame M} {Hk : Hook M} (w : Words Fr Hk) (ab : ∀ μ, T.abar μ ∈ T.dim 7) :
    ∃ W : Submodule ℂ (Lab T), FiniteDimensional ℂ W ∧ ∀ᶠ t in atTop, ∀ i j, w.X.mean.coeff t (ai T i j) ∈ W := by
  haveI := hT.dim_finite w.S.order
  refine ⟨(T.dim w.S.order).map (inl T), inferInstance, ?_⟩
  have a : Tendsto (fun t => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have n := w.hn; have m := w.hm
  have mem (s) (hs : 0 < s) (hr : s ≤ w.S.r₀ (1 / 2)) (V) (hV : V ∈ T.dim w.n) (W) (hW : W ∈ T.dim w.m) :
      w.D s V W ∈ T.dim w.S.order := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have k := w.mean.mean s hs hr V hV W hW (φ ∘ₗ (T.dim w.S.order).mkQ)
    refine k.trans ?_
    have z (x : Metric.sphere (0 : E4) 1) : (φ ∘ₗ (T.dim w.S.order).mkQ) (w.S.dAt V W s x) = 0 := by
      have : (T.dim w.S.order).mkQ (w.S.dAt V W s x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (w.S.D_mem _ _ V hV W hW)
      rw [LinearMap.comp_apply, this, map_zero]
    simp only [z]
    simp [MeasureTheory.average_eq]
  filter_upwards [w.coeff, a.eventually (ge_mem_nhds (w.S.r₀_pos (1 / 2)))] with t b ht i j
  rw [ai, map_sum]
  refine Submodule.sum_mem _ fun μ _ => ?_
  rw [map_smul, b]
  refine Submodule.smul_mem _ _ ⟨_, Submodule.add_mem _ ?_ ?_, rfl⟩
  · exact mem _ (Real.exp_pos _) ht _ (hT.dim_mono (by omega) (ab μ)) _ (hT.dim_mono (by omega) hT.φ_dim.2)
  · exact mem _ (Real.exp_pos _) ht _ (hT.dim_mono (by omega) hT.φ_dim.2) _ (hT.dim_mono (by omega) (ab μ))

theorem abar_dim (hT : Core T) (μ) : T.abar μ ∈ T.dim 7 :=
  Submodule.smul_mem _ _ (hT.δ_dim 1 6 _ (hT.R_dim μ)).1

set_option maxHeartbeats 1600000 in
theorem mean {T : Theory} (hT : Core T) (RC : Stmt.RotationCovariance) (MW : Ward.MeanWardLimit) (Di : Ward.Dictionary)
    {M : Model T} (Fr : Frame M) (Hk : Hook M) (w : Words Fr Hk) (u : XuGap.WeylPair) (hu : XuGap.spinRay u 0 = 1) :
    ∃ a : XuGap.MeanWard M.F u w.Φ, w.X.mean.reads a := by
  let r := Fr.B.rest hu
  let g : SL2 := r.rot
  -- the one-form with index `i` at `u`, seen from `e₀`
  let x (i : Fin 2) (t : ℝ) : Lab T := Fr.R.act g⁻¹ (w.X.mean.coeff t (∑ k, Fr.B.matrix g (XuGap.spinUnit i) k • ai T k 0))
  obtain ⟨W, fW, hW⟩ := coeff_mem (hT := hT) w (abar_dim hT)
  haveI := fW
  have x_eq (i t) : x i t = ∑ k, Fr.B.matrix g (XuGap.spinUnit i) k • Fr.R.act g⁻¹ (w.X.mean.coeff t (ai T k 0)) := by
    simp only [x, map_sum, map_smul]
  have hx : ∀ᶠ t in atTop, ∀ i, x i t ∈ W.map (Fr.R.act g⁻¹) := hW.mono fun t h i => by
    rw [x_eq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (h k 0))
  obtain ⟨d, b, c, -, hc⟩ := Reducible.coord (W.map (Fr.R.act g⁻¹))
  have hs (i) : (fun t => ∑ k, c k (x i t) • b k) =ᶠ[atTop] x i := hx.mono fun t h => (hc _ (h i)).symm
  have fix : ∀ᶠ t in atTop, Fr.R.act g (w.Φ.localSum () t) = w.Φ.localSum () t := by
    filter_upwards [w.X.mean.scalar, w.X.mean.rotate] with t a b
    have e := b g M.s
    rw [w.X.scalar, a, map_smul] at e
    exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) e
  have hq (v) : Fr.R.act g (M.F.rightHook.q (XuGap.oppositeColumn u) v) = M.F.bar 1 (Fr.R.act g v) := by
    rw [Fr.R.right, r.second, q_unit]
  have hp (i v) : Fr.R.act g (M.F.rightHook.p i (conj u) v) = ∑ k, Fr.B.matrix g (XuGap.spinUnit i) k • M.F.deriv k 0 (Fr.R.act g v) := by
    have : M.F.rightHook.p i (conj u) = P M (XuGap.spinUnit i) (conj u) := by
      fin_cases i <;> simp [P, XuGap.spinUnit]
    rw [this, act_P, r.dotted]
    simp only [P, p_unit, LinearMap.sum_apply, LinearMap.smul_apply]
  have lim (i : Fin 2) (f : Module.Dual ℂ (Lab T)) : Tendsto (fun t => f (M.F.rightHook.p i (conj u) (w.Φ.localSum () t) -
      M.F.rightHook.q (XuGap.oppositeColumn u) (∑ k, c k (x i t) • b k))) atTop (𝓝 0) := by
    have k := tendsto_finset_sum Finset.univ fun k (_ : k ∈ Finset.univ) =>
      (limit (hT := hT) MW w k 0 (f ∘ₗ Fr.R.act g⁻¹)).const_mul (Fr.B.matrix g (XuGap.spinUnit i) k)
    simp only [mul_zero, Finset.sum_const_zero] at k
    refine k.congr' ?_
    filter_upwards [hs i, fix] with t a e
    rw [a]
    conv_rhs => rw [← act_inv Fr g (M.F.rightHook.p i (conj u) (w.Φ.localSum () t) - _), map_sub, hq, hp, e]
    have y : Fr.R.act g (x i t) = ∑ k, Fr.B.matrix g (XuGap.spinUnit i) k • w.X.mean.coeff t (ai T k 0) := by
      have := act_inv Fr g⁻¹ (w.X.mean.coeff t (∑ k, Fr.B.matrix g (XuGap.spinUnit i) k • ai T k 0))
      rw [inv_inv] at this
      change Fr.R.act g (Fr.R.act g⁻¹ _) = _
      rw [this]; simp only [map_sum, map_smul]
    rw [y]
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, smul_eq_mul, LinearMap.comp_apply, map_sub, mul_sub]
  choose test rem ht using fun i => SheetTests.mean (M.F.rightHook.p i (conj u)) (M.F.rightHook.q (XuGap.oppositeColumn u)) w.Φ
    (fun k t => c k (x i t)) (fun _ => b) (lim i)
  refine ⟨⟨fun i => ⟨d, fun k t => c k (x i t), fun _ => b, test i, rem i⟩, push (M.F.rightHook.q (XuGap.oppositeColumn u)),
    fun i => push (M.F.rightHook.p i (conj u)), fun i v => rfl, fun i j v => rfl, fun i j => .of_eq (ht i j)⟩, ?_⟩
  filter_upwards [hs 0, hs 1, w.X.mean.rotate] with t a₀ a₁ rot
  change ∑ i, u i • ∑ k, c k (x i t) • b k = _
  rw [Fin.sum_univ_two, a₀, a₁]
  have m : ∑ i, u i • Fr.B.matrix g (XuGap.spinUnit i) = XuGap.spinUnit 0 := by
    rw [← r.first]
    simp only [← map_smul, ← map_sum]
    congr 1
    ext i; fin_cases i <;> simp [XuGap.spinUnit]
  have s : u 0 • x 0 t + u 1 • x 1 t = Fr.R.act g⁻¹ (w.X.mean.coeff t (ai T 0 0)) := by
    simp only [x, ← map_smul, ← map_add]
    congr 2
    have m0 := congrFun m 0; have m1 := congrFun m 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at m0 m1
    have s0 : XuGap.spinUnit 0 0 = 1 := by simp [XuGap.spinUnit]
    have s1 : XuGap.spinUnit 0 1 = 0 := by simp [XuGap.spinUnit]
    rw [s0] at m0; rw [s1] at m1
    simp only [Fin.sum_univ_two]
    linear_combination (norm := module) m0 • ai T 0 0 + m1 • ai T 1 0
  rw [s, ← ray hT, ← r.current Fr.R, rot, act_inv]

end GoT.WardLib.SheetMean
