import WardLib.ModelLabels
import WardDag.Dictionary
open GoT GoT.Ward Matrix Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GoT.WardProof
namespace Dictionary
open GoT.WardLib.ModelLabels
variable {T : Theory}
set_option maxHeartbeats 1000000

def qq (T : Theory) : ℂ := XuGap.descentPhase * ((√(2 / T.a) : ℝ) : ℂ)
theorem qq_sq (h : Core T) : qq T * qq T * T.a = 2 * I := by
  have a := h.a_pos
  have : ((√(2 / T.a) : ℝ) : ℂ) * ((√(2 / T.a) : ℝ) : ℂ) = 2 / T.a := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast a.ne'
  calc _ = (XuGap.descentPhase * XuGap.descentPhase) *
      (((√(2 / T.a) : ℝ) : ℂ) * ((√(2 / T.a) : ℝ) : ℂ)) * T.a := by unfold qq; ring
    _ = _ := by rw [this, XuGap.descentPhase_sq]; field_simp; ring

variable (M : Model T)
def low (v : M.J.resolution.smooth) : T.U.smooth := ⟨v, M.smooth ▸ v.2⟩

theorem lab_eq {V W : T.L} {z w : ℂ} (h : ∀ (f : RealTest) p, M.F.smear f p (lab T V z) = M.F.smear f p (lab T W w)) :
    lab T V z = lab T W w := M.F.detects h

theorem ext_apply (V : T.L) (z : ℂ) (f : Test) (u : T.U.smooth) :
    ext T (V, z) f u = T.field V f u + (z * ∫ x, f x) • u := by
  simp [GoT.Ward.ext, SchwartzMap.integralCLM_apply, smul_smul, mul_comm]

theorem part_par (LA : Stmt.LabelAlgebra) (h : Core T) (p : Bool) (V) :
    T.par (part T p V) = (if p then -1 else 1 : ℂ) • part T p V := by
  have := (LA T h).1 V
  cases p <;> simp [part, this] <;> module

theorem part_δ (LA : Stmt.LabelAlgebra) (h : Core T) (t : Bool) (α) (V) :
    T.δ α (part T (!t) V) = part T t (T.δ α V) ∧ T.δb α (part T (!t) V) = part T t (T.δb α V) := by
  have a := (LA T h).2.1 α V
  constructor <;> cases t <;> simp [part, a.1, a.2]

theorem part_smul (t : Bool) (c : ℂ) (V : T.L) : part T t (c • V) = c • part T t V := by
  simp only [part, map_smul]; module

theorem part_lin (t : Bool) (q : ℂ) (c : Fin 2 → ℂ) (D : Fin 2 → Module.End ℂ T.L) (V : T.L) :
    part T t ((q • ∑ j, c j • D j) V) = q • ∑ j, c j • part T t (D j V) := by
  simp only [part, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Fin.sum_univ_two, map_add, LinearMap.add_apply]
  module

/-- One charge on labels: the pins of `Model` turn `hbar`/`hQ` into `variation`. -/
theorem charge_core (X S : Module.End ℂ M.J.resolution.smooth) (C : Module.End ℂ T.U.smooth) (t : Bool)
    (V W : T.L) (z : ℂ) (f : RealTest)
    (hX : ∀ v, (X v : T.H) = ext T (part T (!t) V, if !t then 0 else z) f.1 (low M v))
    (hS : ∀ v, (S v : T.H) = C (low M v))
    (hC : C * T.field (part T (!t) V) f.1 - T.field (T.par (part T (!t) V)) f.1 * C = T.field W f.1)
    (hp : T.par (part T (!t) V) = (if !t then -1 else 1 : ℂ) • part T (!t) V) (v) :
    (XuGap.gradedAction S (!t) X v : T.H) = T.field W f.1 (low M v) := by
  have e1 : low M (X v) = ext T (part T (!t) V, if !t then 0 else z) f.1 (low M v) := Subtype.ext (hX v)
  have e2 : low M (S v) = C (low M v) := Subtype.ext (hS v)
  have a : (S (X v) : T.H) = C (ext T (part T (!t) V, if !t then 0 else z) f.1 (low M v)) := by rw [hS, e1]
  have b : (X (S v) : T.H) = ext T (part T (!t) V, if !t then 0 else z) f.1 (C (low M v)) := by rw [hX, e2]
  rw [← hC, hp]
  simp only [ext_apply] at a b
  cases t
  · simp only [Bool.not_false, if_true, zero_mul, zero_smul, add_zero] at a b ⊢
    change (S (X v) : T.H) + (X (S v) : T.H) = _
    rw [a, b]; simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false] at a b ⊢
    change (S (X v) : T.H) - (X (S v) : T.H) = _
    rw [a, b]; simp

theorem var_sum (h : Core T) (LA : Stmt.LabelAlgebra) (n : ℂ) (c : Fin 2 → ℂ) (t : Bool) (V : T.L) (f : Test)
    (A : Fin 2 → Module.End ℂ T.U.smooth) (D : Fin 2 → Module.End ℂ T.L)
    (hA : ∀ α W, A α * T.field W f - T.field (T.par W) f * A α = T.field (D α W) f)
    (hD : ∀ α, D α (part T (!t) V) = part T t (D α V)) :
    (n • ∑ j, c j • A j) * T.field (part T (!t) V) f - T.field (T.par (part T (!t) V)) f * (n • ∑ j, c j • A j) =
      T.field (part T t ((n • ∑ j, c j • D j) V)) f := by
  rw [part_lin]
  simp only [← hD, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, ← hA, Fin.sum_univ_two,
    LinearMap.add_apply, map_add]
  ext v
  simp [smul_sub]
  module

theorem bar_lab (LA : Stmt.LabelAlgebra) (h : Core T) (i : Fin 2) (V : T.L) (z : ℂ) :
    M.F.bar i (lab T V z) = lab T (Ub T (qq T) i V) 0 := by
  refine M.F.detects fun f t => ?_
  rw [M.F.hbar]
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [M.smear f t _ 0 v (low M v) rfl, ite_self, ext_apply, zero_mul, zero_smul, add_zero]
  have w := charge_core M (M.F.smear f (!t) (lab T V z)) (M.Z.fields.susy.bar i)
    (-((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.Q j) t V
    (part T t ((-((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.δ j) V)) z f
    (fun v => M.smear f (!t) V z v (low M v) rfl)
    (fun v => by rw [M.bar i v (low M v) rfl]; simp)
    (var_sum h LA _ _ t V f.1 T.Q T.δ (fun α W => (h.variation α W f.1).1) fun α => (part_δ LA h t α V).1)
    (part_par LA h _ _) v
  change (XuGap.descentPhase • (XuGap.gradedAction (M.Z.fields.susy.bar i) (!t) _ v) : M.J.resolution.smooth).1 = _
  change XuGap.descentPhase • (XuGap.gradedAction (M.Z.fields.susy.bar i) (!t) _ v : T.H) = _
  rw [w]
  have : Ub T (qq T) i V = XuGap.descentPhase • ((-((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.δ j) V) := by
    simp only [Ub, qq, LinearMap.smul_apply, smul_smul]; congr 1; ring
  rw [this, part_smul, map_smul]
  rfl

theorem Q_lab (LA : Stmt.LabelAlgebra) (h : Core T) (i : Fin 2) (V : T.L) (z : ℂ) :
    M.F.Q i (lab T V z) = lab T (UQ T (qq T) i V) 0 := by
  refine M.F.detects fun f t => ?_
  rw [M.F.hQ]
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [M.smear f t _ 0 v (low M v) rfl, ite_self, ext_apply, zero_mul, zero_smul, add_zero]
  have w := charge_core M (M.F.smear f (!t) (lab T V z)) (M.Z.fields.susy.Q i)
    (((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.Qb j) t V
    (part T t ((((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.δb j) V)) z f
    (fun v => M.smear f (!t) V z v (low M v) rfl)
    (fun v => by rw [M.Q i v (low M v) rfl]; simp)
    (var_sum h LA _ _ t V f.1 T.Qb T.δb (fun α W => (h.variation α W f.1).2) fun α => (part_δ LA h t α V).2)
    (part_par LA h _ _) v
  change XuGap.descentPhase • (XuGap.gradedAction (M.Z.fields.susy.Q i) (!t) _ v : T.H) = _
  rw [w]
  have : UQ T (qq T) i V = XuGap.descentPhase • (((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.δb j) V := by
    simp only [UQ, qq, LinearMap.smul_apply, smul_smul]
  rw [this, part_smul, map_smul]
  rfl

theorem lab_zero (h : Core T) (V : T.L) (e : lab T V 0 = 0) : V = 0 := by
  have := (Submodule.Quotient.mk_eq_zero _).mp e
  refine h.field_injective V fun f _ => LinearMap.ext fun u => ?_
  have k := congrArg (fun g : Test →ₗ[ℂ] Module.End ℂ T.U.smooth => g f u) (LinearMap.mem_ker.mp this)
  simpa [ext_apply] using k

theorem lab_add (V W : T.L) (z w : ℂ) : lab T V z + lab T W w = lab T (V + W) (z + w) := rfl
theorem lab_smul (c : ℂ) (V : T.L) (z : ℂ) : c • lab T V z = lab T (c • V) (c * z) := rfl
theorem lab_sub (V W : T.L) (z w : ℂ) : lab T V z - lab T W w = lab T (V - W) (z - w) := rfl

/-- `Q_i X = c_X Q_i s`, whatever the offset. -/
theorem QX (h : Core T) (LA : Stmt.LabelAlgebra) (i : Fin 2) : M.F.Q i M.F.X = M.F.cX • M.F.Q i (lab T T.φb 0) := by
  have pe : T.par T.φb = T.φb := (h.φ_scalar _).2
  refine M.F.detects fun f t => ?_
  rw [map_smul, M.F.hQ, M.F.hQ, M.F.hX]
  have s0 (p : Bool) : M.F.smear f p (lab T T.φb 0) = if p then 0 else (M.F.fz f).scalar := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    rw [M.smear f p _ 0 v (low M v) rfl, ite_self, ext_apply]
    cases p
    · simp only [Bool.false_eq_true, if_false]
      rw [M.scalar f v (low M v) rfl]
      have : part T false T.φb = T.φb := by simp [part, pe]; module
      rw [this]; simp
    · have : part T true T.φb = 0 := by simp [part, pe]
      rw [this]; simp
  rw [s0]
  cases t
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, XuGap.anomaly, map_add, map_smul, M.F.common]
    simp [XuGap.Superalgebra.undotted, XuGap.rotatedAction_one]

theorem cX_eq (h : Core T) (LA : Stmt.LabelAlgebra) : M.F.cX = -(2 / 3) * T.r * M.c := by
  have a := M.F.anomaly_eq 0
  have j (i k) : M.F.J i k = lab T (UJ T M.c i k) 0 := M.current i k
  rw [QX M h LA, j, j, bar_lab M LA h, bar_lab M LA h, Q_lab M LA h, lab_sub, constraint h, lab_smul] at a
  have e : lab T ((-(2 / 3) * T.r * M.c - M.F.cX) • UQ T (qq T) 0 T.φb) 0 = 0 := by
    have : lab T ((-(2 / 3) * T.r * M.c) • UQ T (qq T) 0 T.φb) 0 - lab T (M.F.cX • UQ T (qq T) 0 T.φb) 0 = 0 := by
      rw [sub_eq_zero]; simpa using a
    rw [lab_sub, sub_zero, ← sub_smul] at this
    exact this
  rcases smul_eq_zero.mp (lab_zero h _ e) with g | g
  · exact (sub_eq_zero.mp g).symm
  · exfalso
    have q0 : qq T ≠ 0 := fun z => by have := qq_sq h; simp [z] at this
    have : qq T • T.lamb 1 = 0 := by simpa [UQ, eps, Fin.sum_univ_two, Theory.lamb] using g
    have l := (smul_eq_zero.mp this).resolve_left q0
    exact h.Fb_ne (by simp [Theory.Fb, l])

end Dictionary
open Dictionary GoT.WardLib.ModelLabels in
/-- **T4.** -/
theorem Dictionary (LA : Stmt.LabelAlgebra) : GoT.Ward.Dictionary := by
  intro T h M
  have q0 : qq T ≠ 0 := fun z => by have := qq_sq h; simp [z] at this
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have c0 : (M.c : ℂ) ≠ 0 := by exact_mod_cast M.c_ne
  refine ⟨qq T, -(qq T * T.a / 2), q0, neg_ne_zero.mpr (div_ne_zero (mul_ne_zero q0 a0) two_ne_zero),
    fun V z => ⟨?_, ?_⟩, fun i j V z => ?_, fun i j => ?_⟩
  · rw [bar_lab M LA h, (bars _ _).1]
  · rw [bar_lab M LA h, (bars _ _).2]
  · have m := M.F.mixed i j (lab T V z)
    rw [bar_lab M LA h, Q_lab M LA h, bar_lab M LA h, Q_lab M LA h, lab_add, add_zero,
      derivative LA h _ (qq_sq h)] at m
    have : (2 : ℂ) • lab T (Ud T i j V) 0 = (2 : ℂ) • M.F.deriv i j (lab T V z) := by
      rw [← m, lab_smul, mul_zero]
    rw [← smul_right_injective _ (two_ne_zero (α := ℂ)) this]
    simp [Ud]
  · have j' : M.F.J i j = lab T (UJ T M.c i j) 0 := M.current i j
    rw [j', bar_lab M LA h, lab_smul, mul_zero, cX_eq M h LA, descent h _ _ c0]
end GoT.WardProof
