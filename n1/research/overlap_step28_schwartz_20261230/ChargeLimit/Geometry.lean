import ChargeLimit.Signs

/-! The time coordinate in the target is index 3. A gap of six times the
Euclidean cutoff radius in one spatial coordinate suffices. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical

def point (a : Spatial) : X := WithLp.toLp 2 (Fin.snoc (α:=fun _ : Fin 4 => ℝ) a 0)

@[simp] lemma point_space (a : Spatial) (i : Fin 3) : point a i.castSucc = a i :=
  Fin.snoc_castSucc (α:=fun _ : Fin 4 => ℝ) 0 a i
@[simp] lemma point_time (a : Spatial) : point a 3 = 0 := Fin.snoc_last (α:=fun _ : Fin 4 => ℝ) 0 a

@[simp] lemma point_zero : point 0 = 0 := by
  ext i
  cases i using Fin.lastCases with
  | last => exact point_time _
  | cast i => exact point_space _ i

lemma point_add (a b : Spatial) : point (a+b) = point a + point b := by
  ext i
  cases i using Fin.lastCases with
  | last => change point (a+b) 3 = point a 3 + point b 3; simp
  | cast i => simp

lemma lorentzForm_at (v : X) :
    lorentzForm v v = (v 3)^2 - ∑ i : Fin 3, (v i.castSucc)^2 := by
  simp [lorentzForm,metric,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

lemma spacelike {r : ℝ} (hr : 0 < r) {a b : Spatial} (hab : 6*r ≤ ‖a-b‖)
    {x y : X} (hx : ‖x - point a‖ ≤ r) (hy : ‖y - point b‖ ≤ r) :
    lorentzForm (x-y) (x-y) < 0 := by
  have hne : ¬ ‖a-b‖ ≤ 4*r := by linarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hne
  obtain ⟨i,hi⟩ := not_forall.mp hne
  have ha (k : Fin 4) : |x k - point a k| ≤ r :=
    (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (x-point a) k).trans hx)
  have hb (k : Fin 4) : |y k - point b k| ≤ r :=
    (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (y-point b) k).trans hy)
  have htime : |(x-y) 3| ≤ 2*r := by
    have e := ha 3
    have f := hb 3
    simp only [point_time,sub_zero] at e f
    rw [PiLp.sub_apply]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp f).1,(abs_le.mp f).2])
  have hspace : 2*r < |(x-y) i.castSucc| := by
    have e := abs_le.mp (ha i.castSucc)
    have f := abs_le.mp (hb i.castSucc)
    simp only [point_space] at e f
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hi
    rw [PiLp.sub_apply]
    by_contra! h
    apply hi
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have hmain : (x-y) 3 ^ 2 < (x-y) i.castSucc ^ 2 := by
    rw [← sq_abs, ← sq_abs ((x-y) i.castSucc)]
    exact pow_lt_pow_left₀ (htime.trans_lt hspace) (abs_nonneg _) (by decide)
  rw [lorentzForm_at, sub_neg]
  exact hmain.trans_le (Finset.single_le_sum (f:=fun j : Fin 3 => (x-y) j.castSucc ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

def Within (a : Spatial) (r : ℝ) (f : Test) : Prop :=
  ∀ x ∈ tsupport f, ‖x - point a‖ ≤ r

lemma Within.cut (n : ℕ) (f : Test) : Within 0 (2 * radius n) (cut n f) := by
  intro x hx
  simpa [Metric.mem_closedBall,dist_eq_norm] using cut_support n f hx

lemma Within.move {r : ℝ} {f : Test} (hf : Within 0 r f) (a : Spatial) :
    Within a r (f.compSubConstCLM ℂ (point a)) := by
  intro x hx
  have hm : x - point a ∈ tsupport f := by
    have ht : Continuous (fun y : X => y - point a) := continuous_id.sub continuous_const
    exact (ht.closure_preimage_subset (Function.support f)) hx
  simpa using hf _ hm

local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩
abbrev Spin := SpecialLinearGroup (Fin 2) ℂ
def turn : Spin := -1
lemma turn_inv : turn⁻¹ = turn := by
  apply inv_eq_of_mul_eq_one_right
  simp [turn]

namespace Frames

lemma trace_sigma (i j : Fin 4) :
    Matrix.trace (sigma i * sigma j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sigma,pauli,trace_fin_two] <;> norm_num

end Frames

theorem lorentz_one : lorentz 1 = 1 := by
  ext i j
  have h : (1 : Spin).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have hm : metric i * metric i = 1 := by unfold metric; split <;> norm_num
  simp only [lorentz,of_apply,h,conjTranspose_one,Matrix.mul_one,Frames.trace_sigma,
    Matrix.one_apply]
  split
  · subst j
    rw [hm]
    norm_num
  · simp

theorem lorentz_turn : lorentz turn = 1 := by
  rw [← lorentz_one]
  ext i j
  simp [turn,lorentz]

theorem spinor_one : spinor 1 = 1 := by
  have h : (1 : Spin).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  unfold spinor
  rw [inv_one,h,conjTranspose_one,fromBlocks_one]
  ext i j
  simp [Matrix.one_apply]

theorem spinor_turn : spinor turn = -1 := by
  have h : turn.val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  unfold spinor
  rw [turn_inv,h,conjTranspose_neg,conjTranspose_one]
  have hb : fromBlocks (-1:Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1:Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [← fromBlocks_one (l:=Fin 2) (m:=Fin 2) (α:=ℂ)]
    simp only [fromBlocks_neg,neg_zero]
  rw [hb]
  ext i j
  simp [Matrix.one_apply]

theorem covariance_one (l m : Paper.Field) : covariance 1 l m =
    if l = m then 1 else 0 := by
  cases l <;> cases m <;>
    simp [covariance,lorentz_one,spinor_one,Matrix.one_apply]
  split_ifs <;> simp_all

theorem covariance_turn (l m : Paper.Field) : covariance turn l m =
    if l = m then sign (parity l) else 0 := by
  cases l <;> cases m <;>
    simp [covariance,lorentz_turn,turn_inv,spinor_turn,Matrix.one_apply,sign,parity]
  split_ifs <;> simp_all

variable {T : QuantumTheory}

def shifts (W : Kinematics T) : Shifts T.H where
  U a := T.poincare (point a) 1
  add a b x := by
    have h := W.poincare_mul (point a) (point b) 1 1
    rw [lorentz_one,one_mulVec,one_mul] at h
    rw [point_add]
    exact congrArg (fun e : T.H ≃ₗᵢ[ℂ] T.H => e x) h

def act (W : Kinematics T) (a : X) (A : Spin) : Op T :=
  (T.poincare a A).toLinearEquiv.toLinearMap.restrict
    (fun u hu => W.poincare_domain a A u hu)

@[simp] lemma act_val (W : Kinematics T) (a : X) (A : Spin) (u : T.domain) :
    (act W a A u : T.H) = T.poincare a A u := rfl

def move (W : Kinematics T) (a : Spatial) : Op T := act W (point a) 1

lemma move_inv (W : Kinematics T) (a : Spatial) (u : T.domain) :
    move W (-a) (move W a u) = u := by
  apply Subtype.ext
  change (shifts W).U (-a) ((shifts W).U a (u:T.H)) = (u:T.H)
  rw [← (shifts W).add,neg_add_cancel]
  change T.poincare (point 0) 1 u = u
  rw [point_zero,W.poincare_one]
  rfl

def vacuum (W : Kinematics T) : T.domain := ⟨T.vacuum,W.vacuum_mem⟩

lemma fixed (W : Kinematics T) (a : X) (A : Spin) :
    act W a A (vacuum W) = vacuum W := Subtype.ext (W.vacuum_invariant a A)

theorem move_field (W : Kinematics T) (a : Spatial) (l : Paper.Field)
    (f : Test) (u : T.domain) :
    move W a (T.field l f u) =
      T.field l (f.compSubConstCLM ℂ (point a)) (move W a u) := by
  apply Subtype.ext
  have he (x : X) :
      (f.compSubConstCLM ℂ (point a)) (point a + WithLp.toLp 2 (lorentz 1 *ᵥ x.ofLp)) =
      f x := by simp [lorentz_one]
  simpa only [move,act_val,covariance_one,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true] using W.covariant (point a) 1 l f _ u (move W a u) he rfl

theorem turn_field (W : Kinematics T) (l : Paper.Field) (f : Test) (u : T.domain) :
    act W 0 turn (T.field l f u) =
      sign (parity l) • T.field l f (act W 0 turn u) := by
  apply Subtype.ext
  have he (x : X) : f (0 + WithLp.toLp 2 (lorentz turn *ᵥ x.ofLp)) = f x := by
    simp [lorentz_turn]
  simpa only [act_val,covariance_turn,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,Submodule.coe_smul] using W.covariant 0 turn l f f u (act W 0 turn u) he rfl

end ChargeLimit.Physical
