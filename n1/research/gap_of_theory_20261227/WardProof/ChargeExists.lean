import WardLib.StressCharge
import WardLib.StressDefs
import WardDag.ChargeExists
import WardDag.StressOrdinary
import WardDag.Dictionary
import WardLib.StressMatch

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT.WardProof.ChargeExists
open GoT Ward WardLib ModelCharges StressCharge XuGap.NativeSchwartz
variable {T : Theory}

def labL (T : Theory) : T.L →ₗ[ℂ] Lab T := (Submodule.mkQ _).comp (LinearMap.inl ℂ T.L ℂ)
theorem labL_eq (V : T.L) : lab T V 0 = labL T V := rfl

abbrev uQ (T : Theory) := StressMatch.Q T (qq T) 1
abbrev uB (T : Theory) := StressMatch.bar T (qq T) 1
abbrev uD (T : Theory) := StressMatch.deriv T (qq T) 1

theorem Q_eq (h : Core T) (M : Model T) (i V) : M.F.Q i (labL T V) = labL T (uQ T i V) := by
  rw [← labL_eq, Q_lab M h, labL_eq]; congr 1
  simp [ModelLabels.UQ, StressMatch.Q]
theorem B_eq (h : Core T) (M : Model T) (i V) : M.F.bar i (labL T V) = labL T (uB T i V) := by
  rw [← labL_eq, bar_lab M h, labL_eq]; congr 1
  simp [ModelLabels.Ub, StressMatch.bar]
theorem D_eq (h : Core T) (M : Model T) (i j V) : M.F.deriv i j (labL T V) = labL T (uD T i j V) := by
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← M.F.mixed, Q_eq h, B_eq h, B_eq h, Q_eq h, ← map_add, ← map_smul]
  congr 1
  simp only [uD, StressMatch.deriv, LinearMap.smul_apply, LinearMap.add_apply, Module.End.mul_apply]
  module
theorem J_eq (M : Model T) (i j) : M.F.J i j = labL T (StressMatch.J T M.c i j) := M.current i j

theorem eps_eq : XuGap.spinEps = eps := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [XuGap.spinEps, eps]

abbrev W (M : Model T) (κ : ℝ) := StressMatch.fzStress (uQ T) (uB T) (uD T) (StressMatch.J T M.c) κ

theorem pair_eq (h : Core T) (M : Model T) (x y) : currentPair M.F x y =
    labL T (StressMatch.currentPair (uQ T) (uB T) (uD T) (StressMatch.J T M.c) x y) := by
  rw [currentPair, J_eq, B_eq h, Q_eq h, D_eq h, ← map_sub]; rfl
theorem cur_eq (h : Core T) (M : Model T) (κ) (x y) : currentStress M.F κ x y =
    labL T (StressMatch.currentStress (uQ T) (uB T) (uD T) (StressMatch.J T M.c) κ x y) := by
  rw [currentStress, pair_eq h, pair_eq h, ← map_add, ← map_smul]; rfl
theorem fz_eq (h : Core T) (M : Model T) (κ) (x y) : fzStress M.F κ x y = labL T (W M κ x y) := by
  rw [fzStress, traceCorrection, cur_eq h, cur_eq h, cur_eq h, cur_eq h, cur_eq h, XuGap.spinMetric, eps_eq,
    ← map_sub, ← map_sub, ← map_add, ← map_neg, ← map_smul, ← map_add]; rfl
theorem read_eq (h : Core T) (M : Model T) (κ) (j k) : XuGap.readTwo (fzStress M.F κ) j k =
    labL T (StressMatch.readTwo (W M κ) j k) := by
  have p (μ) (v : StressMatch.Slot → T.L) : XuGap.pauliRead μ (fun x => labL T (v x)) = labL T (StressMatch.pauliRead μ v) := by
    unfold XuGap.pauliRead StressMatch.pauliRead
    split_ifs <;> simp only [map_smul, map_add, map_sub]
  have e : fzStress M.F κ = fun x y => labL T (W M κ x y) := funext fun x => funext (fz_eq h M κ x)
  unfold XuGap.readTwo StressMatch.readTwo
  rw [e]
  simp only [p]

/-- Upstream's smeared stress is our momentum density. -/
theorem stress_eq (LA : Stmt.LabelAlgebra) (h : Core T) (M : Model T) (j : Fin 4) (r : ℝ) (hr : 1 ≤ r) (v) :
    (stressForm M.C (2 * M.c) j 0 (fixedWindow r) v : T.H) = T.field (T.momentumDensity j) (win r hr) (low M v) := by
  have c0 : (M.c : ℂ) ≠ 0 := by exact_mod_cast M.c_ne
  have k := StressMatch.stress_match LA h (qq T) 1 (by rw [one_mul, mul_one]; exact qq_sq h) M.c (2 * M.c)
    (mul_ne_zero two_ne_zero M.c_ne) j
  rw [show (2 * M.c / ((2 * M.c : ℝ) : ℂ) : ℂ) = 1 by push_cast; field_simp, one_smul, StressMatch.real_density h] at k
  have d := density M (StressMatch.readTwo (W M (2 * M.c)) j 0) (fixedWindow r) (fixed_compact hr) v
  have e : (stressForm M.C (2 * M.c) j 0 (fixedWindow r) v : T.H) = (XuGap.hookSign j * XuGap.hookSign 0 : ℝ) •
      (chartDensity M.C (XuGap.readTwo (fzStress M.F (2 * M.c)) j 0) (fixedWindow r) v : T.H) := rfl
  have m : T.field (((StressMatch.hookSign j * StressMatch.hookSign 0 : ℝ) : ℂ) • StressMatch.readTwo (W M (2 * M.c)) j 0)
      (win r hr) (low M v) = ((StressMatch.hookSign j * StressMatch.hookSign 0 : ℝ) : ℂ) •
        T.field (StressMatch.readTwo (W M (2 * M.c)) j 0) (win r hr) (low M v) := by
    rw [map_smul]; rfl
  rw [e, read_eq h, ← k, m]
  rw [labL_eq] at d
  rw [d]
  exact (Complex.coe_smul _ _).symm

end GoT.WardProof.ChargeExists

namespace GoT
open Ward WardLib ModelCharges StressCharge XuGap.NativeSchwartz WardProof.ChargeExists in
theorem WardProof.ChargeExists (LA : Stmt.LabelAlgebra) (SO : Ward.StressOrdinary) (_ : Ward.Dictionary) :
    Ward.ChargeExists := fun T h M => by
  refine ⟨2 * M.c, mul_ne_zero two_ne_zero M.c_ne, ?_⟩
  rintro ⟨p, l⟩ g hg j u v ε he b
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  obtain ⟨r, h1, hb, hS⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop b).and
    (SO T h j (part T p V) g hg))).exists
  refine ⟨r, hb, ?_⟩
  suffices e : stressAction M.C (2 * M.c) (p, lab T V z) g j r = momentumAction (Z := M.Z) (p, lab T V z) g j by
    erw [e, dist_self]; exact he
  refine LinearMap.ext fun x => Subtype.ext ?_
  let A := (M.Z.fields.smear (p, lab T V z) g).act
  let X := stressForm M.C (2 * M.c) j 0 (fixedWindow r)
  have hA (y) : low M (A y) = T.field (part T p V) g (low M y) + ((if p then 0 else z) * ∫ x, g x) • low M y :=
    Subtype.ext ((ModelPinned.smear_pinned M p V z g hg y (low M y) rfl).trans (by rw [ext_apply]))
  have hX (y) : low M (X y) = T.field (T.momentumDensity j) (win r h1) (low M y) :=
    Subtype.ext (stress_eq LA h M j r h1 y)
  have hP (y) : low M (M.Z.fields.raisedP j y) = T.U.P j (low M y) := Subtype.ext (raised h M j y)
  have k := congrArg (fun B : Module.End ℂ T.U.smooth => B (low M x)) (hS (win r h1) (win_profile r h1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at k
  have k' : low M (X (A x)) - low M (A (X x)) =
      low M (M.Z.fields.raisedP j (A x)) - low M (A (M.Z.fields.raisedP j x)) := by
    simp only [hA, hX, hP, map_add, map_smul]
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, k]
  have k'' := congrArg (fun y : T.U.smooth => (I : ℂ) • (y : T.H)) k'
  exact k''
end GoT
