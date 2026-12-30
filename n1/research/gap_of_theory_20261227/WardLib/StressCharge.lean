import WardLib.ModelCharges
import WardLib.ModelPinned
import D4Bridge.WeakNormalization
/-! Upstream's momentum, its window and its smeared charge density in terms of `T`. -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardLib.StressCharge
open GoT Ward ModelCharges XuGap.NativeSchwartz
variable {T : Theory}

/-- Pauli read of the anticommutator. -/
theorem P_read {D : Type*} [AddCommGroup D] [Module ℂ D] {A : Fin 2 → Fin 2 → Module.End ℂ D}
    {P : Fin 4 → Module.End ℂ D} (h : ∀ i j, A i j = ∑ μ, pauli μ i j • P μ) (μ : Fin 4) :
    P μ = XuGap.pauliRead μ fun x => A x.1 x.2 := by
  simp only [h, Fin.sum_univ_four]
  fin_cases μ <;> simp [XuGap.pauliRead, pauli] <;> match_scalars <;> (try ring_nf) <;> (try simp only [I_sq]) <;> (try ring_nf)

set_option maxHeartbeats 2000000 in
/-- Upstream's upper momentum is ours. -/
theorem raised (h : Core T) (M : Model T) (j : Fin 4) (v) :
    (M.Z.fields.raisedP j v : T.H) = T.U.P j (low M v) := by
  let n : ℂ := ((√(2 / T.a) : ℝ) : ℂ)
  have nn : n * n * T.a = 2 := by
    have a := h.a_pos
    have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast a.ne'
    have : n * n = 2 / T.a := by
      change ((√(2 / T.a) : ℝ) : ℂ) * ((√(2 / T.a) : ℝ) : ℂ) = 2 / T.a
      rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    rw [this]; field_simp
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = T.a := ⟨_, rfl⟩
  rw [← hA] at nn
  let S := M.Z.fields.susy
  have q (i v) : low M (S.Q i v) = n • ∑ j, eps i j • T.Qb j (low M v) :=
    Subtype.ext (by rw [show (low M (S.Q i v) : T.H) = S.Q i v from rfl, M.Q i v (low M v) rfl]; simp [n])
  have b (i v) : low M (S.bar i v) = -n • ∑ j, eps i j • T.Q j (low M v) :=
    Subtype.ext (by rw [show (low M (S.bar i v) : T.H) = S.bar i v from rfl, M.bar i v (low M v) rfl]; simp [n])
  have mix (α β) (u : T.U.smooth) : T.Q α (T.Qb β u) + T.Qb β (T.Q α u) = -A • ∑ μ, pauli μ α β • T.U.P μ u := by
    rw [hA]
    have := congrArg (fun X : Module.End ℂ T.U.smooth => X u) (h.charge_mixed α β)
    simpa using this
  have key (i j) : S.Q i (S.bar j v) + S.bar j (S.Q i v) = (2 : ℂ) • XuGap.bispinor S.P i j v := by
    have := congrArg (fun X : Module.End ℂ _ => X v) (S.mixed i j)
    simpa using this
  have lowa (x y : M.J.resolution.smooth) : low M (x + y) = low M x + low M y := rfl
  have lows (c : ℂ) (x : M.J.resolution.smooth) : low M (c • x) = c • low M x := rfl
  have key' (i j) : (2 : ℂ) • low M (XuGap.bispinor S.P i j v) =
      (n * n) • ∑ k, ∑ l, (eps i k * -eps j l) • -A • ∑ μ, pauli μ l k • T.U.P μ (low M v) := by
    rw [← lows, ← key, lowa, q, b, b, q]
    simp only [← mix, map_smul, map_sum, Fin.sum_univ_two, map_add]
    module
  have r (μ) : S.P μ v = XuGap.pauliRead μ fun x => XuGap.bispinor S.P x.1 x.2 v := by
    have := congrArg (fun X : Module.End ℂ _ => X v) (XuGap.pauliRead_bispinor S.P μ)
    refine this.symm.trans ?_
    fin_cases μ <;> simp [XuGap.pauliRead]
  have two (x y : T.U.smooth) (e : (2 : ℂ) • x = (2 : ℂ) • y) : x = y := smul_right_injective _ two_ne_zero e
  have res (i j) : low M (XuGap.bispinor S.P i j v) =
      ∑ μ, (pauli μ i j * if μ = 0 then 1 else -1) • T.U.P μ (low M v) := by
    apply two
    rw [key']
    have nn' : n ^ 2 * A = 2 := by rw [← nn]; ring
    simp only [Fin.sum_univ_two, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [eps, pauli] <;> match_scalars <;> ring_nf <;>
      first | linear_combination nn' | linear_combination (-1 : ℂ) * nn' | linear_combination I * nn' | linear_combination (-I) * nn' | skip
  have lowP : low M (S.P j v) = (if j = 0 then 1 else -1 : ℂ) • T.U.P j (low M v) := by
    have rr : low M (S.P j v) = XuGap.pauliRead j fun x => low M (XuGap.bispinor S.P x.1 x.2 v) := by
      rw [r]
      fin_cases j <;> rfl
    rw [rr]
    simp only [res, Fin.sum_univ_four]
    fin_cases j <;> simp [XuGap.pauliRead, pauli] <;> match_scalars <;> (try ring_nf) <;> (try simp only [I_sq]) <;> (try ring_nf)
  change (low M (M.Z.fields.raisedP j v) : T.H) = _
  rw [XuGap.ContinuumFields.raisedP]
  split_ifs with hj
  · rw [lowP, if_pos hj, one_smul]
  · change (-low M (S.P j v) : T.U.smooth).1 = _
    rw [lowP, if_neg hj, neg_one_smul, neg_neg]

/-- Upstream's fixed window as a test function. -/
def win (r : ℝ) (hr : 1 ≤ r) : Test := XuGap.realSpaceTest (fixedWindow r) (fixed_compact hr)

theorem win_profile (r : ℝ) (hr : 1 ≤ r) : ChargeProfile r (2 * r) (win r hr) := by
  refine ⟨XuGap.realSpaceTest_compact _ _, fixedTime,
    fun y => XuGap.hookWall (r⁻¹ • (WithLp.equiv 2 (Fin 3 → ℝ)).symm y), fun x => ?_, ?_, ?_, fun y hy => ?_⟩
  · change (((fixedWindow r).val x : ℝ) : ℂ) = _
    rw [fixedWindow, ordinary_value, XuGap.hookChi_apply, mul_comm]
    rfl
  · exact closure_minimal (fixed_support hr) isClosed_Icc
  · exact fixedTimeBump.integral_normed
  · apply XuGap.hookWall.one_of_mem_closedBall
    have hp : 0 < r := by linarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp]
    change _ ≤ r * 2
    rw [EuclideanSpace.norm_eq, mul_comm]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simpa using hy

/-- The density of a label of ours, over a window. -/
theorem density (M : Model T) (W : T.L) (f : XuGap.HookFn) (hf : HasCompactSupport f.val) (v) :
    (chartDensity M.C (lab T W 0) f v : T.H) = T.field W (XuGap.realSpaceTest f hf) (low M v) := by
  rw [chart_core M.C _ f hf]
  change (((M.Z.fields.smear (M.C.label false _) _).act v + (M.Z.fields.smear (M.C.label true _) _).act v :
    M.J.resolution.smooth) : T.H) = _
  rw [Submodule.coe_add, M.label, M.label]
  erw [ModelPinned.smear_pinned M false W 0 _ (XuGap.realSpaceTest_compact f hf) v (low M v) rfl,
    ModelPinned.smear_pinned M true W 0 _ (XuGap.realSpaceTest_compact f hf) v (low M v) rfl]
  simp only [ite_self, ext_apply, zero_mul, zero_smul, add_zero, Bool.false_eq_true, if_false, if_true]
  rw [← Submodule.coe_add, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add]
  have e : part T false W + part T true W = W := by
    simp only [part, Bool.false_eq_true, if_false, if_true]
    module
  rw [e]
end GoT.WardLib.StressCharge
#print axioms GoT.WardLib.StressCharge.raised
