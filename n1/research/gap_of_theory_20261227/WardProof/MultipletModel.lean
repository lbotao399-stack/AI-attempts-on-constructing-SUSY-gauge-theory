import WardDag.MultipletModel
import WardDag.SpinTwoTable
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.AxialReal
import GoT.Stmt.StaticField
import GoT.Stmt.VacuumValue
import GoT.Stmt.OppositeCurl
import WardLib.MultipletMaps

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
open Ward WardLib.ModelLabels WardLib.ModelCharges WardLib.MultipletMaps
set_option maxHeartbeats 1000000

namespace MultipletModel
variable {T : Theory}

theorem kerU (h : Core T) (q : ℂ) (i : Fin 2) (V z) (e : (V, z) ∈ LinearMap.ker (ext T)) :
    UQ T q i V = 0 ∧ Ub T q i V = 0 := by
  constructor
  · simp [UQ, (ker_δ h e _).2]
  · simp [Ub, (ker_δ h e _).1]

def LQ (h : Core T) (i : Fin 2) : Module.End ℂ (Lab T) := desc (UQ T (qq T) i) fun V z e => (kerU h _ i V z e).1
def LB (h : Core T) (i : Fin 2) : Module.End ℂ (Lab T) := desc (Ub T (qq T) i) fun V z e => (kerU h _ i V z e).2
def LD (h : Core T) (i j : Fin 2) : Module.End ℂ (Lab T) := (1 / 2 : ℂ) • (LB h j * LQ h i + LQ h i * LB h j)

theorem LQ_lab (h : Core T) (i V z) : LQ h i (lab T V z) = lab T (UQ T (qq T) i V) 0 := rfl
theorem LB_lab (h : Core T) (i V z) : LB h i (lab T V z) = lab T (Ub T (qq T) i V) 0 := rfl
theorem LD_lab (LA : Stmt.LabelAlgebra) (h : Core T) (i j V z) : LD h i j (lab T V z) = lab T (Ud T i j V) 0 := by
  have e : LD h i j (lab T V z) = (1 / 2 : ℂ) • (lab T (Ub T (qq T) j (UQ T (qq T) i V)) 0 +
    lab T (UQ T (qq T) i (Ub T (qq T) j V)) 0) := rfl
  rw [e, lab_add, lab_smul, derivative LA h _ (qq_sq h), smul_smul]; norm_num

variable {b : Base T} {Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)}

theorem Q_tr (H : FieldPins b Φ) (i) :
    Φ.susy.Q i = tr b (((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.Qb j) :=
  tr_eq b fun v u e => by rw [H.Q i v u e]; simp
theorem bar_tr (H : FieldPins b Φ) (i) :
    Φ.susy.bar i = tr b (-((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.Q j) :=
  tr_eq b fun v u e => by rw [H.bar i v u e]; simp

theorem smear_Q (h : Core T) (H : FieldPins b Φ) (f : Test) (t i) (v : Lab T) :
    sm b h f t (LQ h i v) = Φ.susy.undotted i (!t) (sm b h f (!t) v) := by
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change sm b h f t (lab T (UQ T (qq T) i V) 0) =
    XuGap.descentPhase • XuGap.gradedAction (Φ.susy.Q i) (!t) (sm b h f (!t) (lab T V z))
  rw [sm_lab, sm_lab, Q_tr H, tr_graded, ite_self,
    charge h _ _ t V z f T.Qb T.δb (fun α W => (h.variation α W f).2) (fun α => (part_δ h t α V).2)]
  have : UQ T (qq T) i V = XuGap.descentPhase • (((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.δb j) V := by
    simp only [UQ, qq, LinearMap.smul_apply, smul_smul]
  rw [this, part_smul, show ∀ W : T.L, ((XuGap.descentPhase • W, 0) : T.L × ℂ) = XuGap.descentPhase • (W, 0) from
    fun W => by simp, map_smul, LinearMap.smul_apply, (tr b).map_smul]

theorem smear_bar (h : Core T) (H : FieldPins b Φ) (f : Test) (t i) (v : Lab T) :
    sm b h f t (LB h i v) = Φ.susy.dotted i (!t) (sm b h f (!t) v) := by
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change sm b h f t (lab T (Ub T (qq T) i V) 0) =
    XuGap.descentPhase • XuGap.gradedAction (Φ.susy.bar i) (!t) (sm b h f (!t) (lab T V z))
  rw [sm_lab, sm_lab, bar_tr H, tr_graded, ite_self,
    charge h _ _ t V z f T.Q T.δ (fun α W => (h.variation α W f).1) (fun α => (part_δ h t α V).1)]
  have : Ub T (qq T) i V = XuGap.descentPhase • ((-((√(2 / T.a) : ℝ) : ℂ) • ∑ j, eps i j • T.δ j) V) := by
    simp only [Ub, qq, LinearMap.smul_apply, smul_smul]; congr 1; ring
  rw [this, part_smul, show ∀ W : T.L, ((XuGap.descentPhase • W, 0) : T.L × ℂ) = XuGap.descentPhase • (W, 0) from
    fun W => by simp, map_smul, LinearMap.smul_apply, (tr b).map_smul]

theorem smear_deriv (h : Core T) (H : FieldPins b Φ) (f : Test) (t i k) (v : Lab T) :
    sm b h f t (LD h i k v) = Φ.susy.deriv i k (sm b h f t v) := by
  have e : LD h i k v = (1 / 2 : ℂ) • (LB h k (LQ h i v) + LQ h i (LB h k v)) := rfl
  have m := Φ.susy.descent_mixed i k t (sm b h f t v)
  rw [e, map_smul, map_add, smear_bar h H, smear_Q h H, smear_Q h H, smear_bar h H, Bool.not_not, m, smul_smul]
  norm_num

/-- Even labels. -/
theorem sm_even (h : Core T) (f : Test) {V : T.L} (e : T.par V = V) :
    sm b h f false (lab T V 0) = tr b (T.field V f) ∧ sm b h f true (lab T V 0) = 0 := by
  have p0 : part T false V = V := by simp only [part, e]; simp; module
  have p1 : part T true V = 0 := by simp [part, e]
  have x (W : T.L) : ext T (W, 0) f = T.field W f := by ext u; rw [ext_apply]; simp
  rw [sm_lab, sm_lab, ite_self, ite_self, p0, p1, x, x]
  exact ⟨rfl, by rw [map_zero, LinearMap.zero_apply]; exact (tr b).toLinearMap.map_zero⟩

theorem par_star (h : Core T) {V : T.L} (e : T.par V = V) : T.par (T.star V) = T.star V := by
  have k := star_rot_lor h (-1) (-1) conj_neg_one V
  exact k.symm.trans (congrArg T.star e)

theorem par_φb (h : Core T) : T.par T.φb = T.φb := (h.φ_scalar _).2
theorem par_R (h : Core T) (α β) : T.par (T.bi T.R α β) = T.bi T.R α β := by
  have k := h.R_vector (-1) (-1) α β
  rw [Theory.par, k]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two, inv_neg_one]
theorem par_UJ (h : Core T) (c i j) : T.par (UJ T c i j) = UJ T c i j := by
  simp only [UJ, map_smul, map_sum, par_R h]

theorem star_UJ (h : Core T) (AR : Stmt.AxialReal) (i j) : T.star (UJ T 1 i j) = UJ T 1 j i := by
  have a := AR T h
  fin_cases i <;> fin_cases j <;>
    simp [UJ, map_smulₛₗ, Fin.sum_univ_two, eps, a]

theorem adj (h : Core T) (f : RealTest) {V W : T.L} (e : T.star W = V) (hW : T.par W = W) :
    XuGap.CoreAdjoint (sm b h f.1 false (lab T V 0)) (sm b h f.1 false (lab T W 0)) := by
  have hV : T.par V = V := e ▸ par_star h hW
  rw [(sm_even h f.1 hW).1, (sm_even h f.1 hV).1]
  refine tr_adj b ?_
  have := adj_field h W f.1
  rwa [real_cj, e] at this

/-- `cX`. -/
def cx (T : Theory) : ℂ := -(2 / 3) * T.r * 1

/-- The multiplet at one real test. -/
def fz (h : Core T) (H : FieldPins b Φ) (AR : Stmt.AxialReal) (f : RealTest) : XuGap.FZ Φ.susy where
  cX := cx T
  nonzero := by simp [cx, h.r_ne]
  offset := 0
  scalar := sm b h f.1 false (lab T T.φb 0)
  scalarStar := sm b h f.1 false (lab T (T.star T.φb) 0)
  adjoint := by
    have a := adj (b := b) h f (V := T.star T.φb) rfl (par_φb h)
    intro x y
    rw [← inner_conj_symm, ← a y x, inner_conj_symm]
  J i j := sm b h f.1 false (lab T (UJ T 1 i j) 0)
  reality i j := adj h f (star_UJ h AR j i) (par_UJ h _ _ _)
  chiral i := by
    have k := smear_bar h H f.1 true i (lab T T.φb 0)
    rw [LB_lab, chiral h, show lab T (0 : T.L) 0 = 0 from rfl, map_zero] at k
    exact ((smul_eq_zero.mp k.symm).resolve_left (Complex.exp_ne_zero _))
  constraint i := by
    have k (j V) := smear_bar h H f.1 true j (lab T V 0)
    have l := smear_Q h H f.1 true i (lab T T.φb 0)
    simp only [Bool.not_true] at k l
    rw [← k, ← k, ← map_sub, LB_lab, LB_lab, lab_sub, constraint h, sub_zero, XuGap.anomaly, zero_smul, add_zero,
      map_smul, ← l, LQ_lab, ← (sm b h f.1 true).map_smul, lab_smul, mul_zero]
    rfl
end MultipletModel
open MultipletModel

theorem WardProof.MultipletModel (LA : Stmt.LabelAlgebra) (AR : Stmt.AxialReal) (_ : Stmt.StaticField)
    (_ : Stmt.VacuumValue) (_ : Stmt.OppositeCurl) (S2 : Ward.SpinTwoTable) : Ward.MultipletModel := by
  intro T h b Φ H
  obtain ⟨τ, τd, τr, τh, τc⟩ := S2 T h
  set B := τ (mono 4 ![1, 0]) with hB
  have parB : T.par B = B := by
    rw [Theory.par, hB, τr]
    congr 1
    funext i
    fin_cases i <;> simp [mono, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  set k : ℂ := (-1 / (2 * cx T)) * (-I) with hk
  have parkB : T.par (k • B) = k • B := by rw [map_smul, parB]
  let F : XuGap.PointMultiplet Φ.susy (Lab T) RealTest :=
    { fz := fz h H AR
      cX := cx T
      common := fun _ => rfl
      smear := fun f p => sm b h f.1 p
      detects := fun e => detects b h e
      Q := LQ h
      bar := LB h
      deriv := LD h
      hQ := fun f t i v => smear_Q h H f.1 t i v
      hbar := fun f t i v => smear_bar h H f.1 t i v
      hd := fun f t i j v => smear_deriv h H f.1 t i j v
      J := fun i j => lab T (UJ T 1 i j) 0
      X := cx T • lab T T.φb 0
      Xstar := conj (cx T) • lab T (T.star T.φb) 0
      Bstar := lab T (k • B) 0
      hJ := fun f t i j => by
        cases t
        · rfl
        · exact (sm_even h f.1 (par_UJ h _ _ _)).2
      hX := fun f t => by
        cases t
        · change sm b h f.1 false _ = cx T • sm b h f.1 false _ + (0 : ℂ) • 1
          rw [map_smul, zero_smul, add_zero]
        · change sm b h f.1 true _ = 0
          rw [map_smul, (sm_even h f.1 (par_φb h)).2, smul_zero]
      hStar := fun f t => by
        cases t
        · change sm b h f.1 false _ = conj (cx T) • sm b h f.1 false _ + (conj (0 : ℂ)) • 1
          rw [map_smul, map_zero, zero_smul, add_zero]
        · change sm b h f.1 true _ = 0
          rw [map_smul, (sm_even h f.1 (par_star h (par_φb h))).2, smul_zero]
      hEven := fun f => (sm_even h f.1 parkB).2
      curl := fun f => by
        have e (j V) := smear_bar h H f.1 true j (lab T V 0)
        have d (i j V) := smear_deriv h H f.1 true i j (lab T V 0)
        simp only [Bool.not_true] at e
        change Φ.susy.deriv 1 0 ((-1 / (2 * cx T)) • Φ.susy.dotted 0 false (sm b h f.1 false (lab T (UJ T 1 0 0) 0))) -
          Φ.susy.deriv 0 0 ((-1 / (2 * cx T)) • Φ.susy.dotted 0 false (sm b h f.1 false (lab T (UJ T 1 1 0) 0))) = _
        rw [← e, ← e, ← e, map_smul, map_smul, LB_lab, LB_lab, LB_lab, ← d, ← d, LD_lab LA, LD_lab LA,
          ← (sm b h f.1 true).map_smul, ← (sm b h f.1 true).map_smul]
        refine ((sm b h f.1 true).map_sub _ _).symm.trans (congrArg _ ?_)
        rw [lab_smul, lab_smul, lab_sub, ← smul_sub, curlMatch h, sub_self, (bars _ _).1, τc,
          smul_smul, (T.δ 0).map_smul, smul_smul]
        congr 2
        rw [hk]; ring }
  refine ⟨F, ?_, ?_, ⟨1, one_ne_zero, fun i j => ?_⟩, k • B, (T.dim 8).smul_mem _ (τd _), rfl, ?_, ?_⟩
  · intro f p V z v u e
    change (sm b h f.1 p (lab T V z) v : T.H) = _
    rw [sm_lab, tr_apply b _ v u e]
  · intro f v u e
    change (sm b h f.1 false (lab T T.φb 0) v : T.H) = _
    rw [(sm_even h f.1 (par_φb h)).1, tr_apply b _ v u e]
  · change lab T (UJ T 1 i j) 0 = _
    simp only [UJ, ofReal_one]
  · intro z A hA D
    rw [map_smul, hB, τr, hA, smul_comm (z ^ 4) k, ← map_smul τ (z ^ 4)]
    congr 2
    funext i
    fin_cases i <;> simp [mono, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t A hA
    rw [map_smul, τh.2 t A hA]

end GoT
