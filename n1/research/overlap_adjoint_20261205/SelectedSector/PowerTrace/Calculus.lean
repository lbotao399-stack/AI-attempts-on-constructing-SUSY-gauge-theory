import MassPair.Path

/-! One scalar correction squares the loss. The estimate holds on the entire closed unit interval, including a fully lost direction. -/
namespace XuGap.PowerTrace
noncomputable section
open scoped BigOperators

section
variable {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)

def factor (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => factor x j * (1 + (1 - (1-x)*(factor x j)^4)/4)

def loss (x : ℝ) (j : ℕ) := 1 - (1-x)*(factor x j)^4

include hx in
theorem step : 1 - (1-x)*(1+x/4)^4 ∈ Set.Icc 0 (x^2) := by
  have a := hx.1
  have b := sub_nonneg.mpr hx.2
  constructor
  · rw [show 1 - (1-x)*(1+x/4)^4 = x^2*(160+80*x+15*x^2+x^3)/256 by ring]
    positivity
  · rw [← sub_nonneg,show x^2-(1-(1-x)*(1+x/4)^4) =
        x^2*(1-x)*(96+16*x+x^2)/256 by ring]
    positivity

theorem next (x : ℝ) (j : ℕ) :
    loss x (j+1) = 1 - (1-loss x j)*(1+loss x j/4)^4 := by
  simp only [loss,factor,mul_pow,sub_sub_cancel,mul_assoc]

include hx in
theorem power (j : ℕ) : loss x j ∈ Set.Icc 0 (x^(2^j:ℕ)) := by
  induction j with
  | zero => simp [loss,factor,hx.1]
  | succ j ih =>
    have u := ih.2.trans (pow_le_one₀ hx.1 hx.2)
    have s := step (x:=loss x j) ⟨ih.1,u⟩
    rw [next,pow_succ 2,pow_mul]
    exact ⟨s.1,s.2.trans (pow_le_pow_left₀ ih.1 ih.2 _)⟩

include hx in
theorem unit (j : ℕ) : loss x j ∈ Set.Icc 0 1 :=
  ⟨(power hx j).1,(power hx j).2.trans (pow_le_one₀ hx.1 hx.2)⟩

include hx in
theorem growth (j : ℕ) : factor x j ∈ Set.Icc 1 ((5/4)^j) := by
  induction j with
  | zero => simp [factor]
  | succ j ih =>
    have u : 1+loss x j/4 ∈ Set.Icc (1:ℝ) (5/4) := by
      constructor <;> linarith [(unit hx j).1,(unit hx j).2]
    rw [pow_succ]
    exact ⟨one_le_mul_of_one_le_of_one_le ih.1 u.1,
      mul_le_mul ih.2 u.2 (zero_le_one.trans u.1) (by positivity)⟩

end

/-! Evaluate the correcting polynomial by matrix operations only. Unitary diagonalization will be used to prove bounds, without selecting a measurable eigenbasis. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ)

def correction : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | j+1 => correction j * (1+(1/4:ℂ) • (1 - (1-X)*(correction j)^4))

def residual (j : ℕ) := 1 - (1-X)*(correction X j)^4

theorem central {A : Matrix ι ι ℂ} (a : Commute A X) (j : ℕ) :
    Commute A (correction X j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih =>
    rw [correction]
    have e := Commute.one_right A
    exact ih.mul_right (e.add_right ((e.sub_right
      ((e.sub_right a).mul_right (ih.pow_right 4))).smul_right _))

theorem hermitian (h : star X=X) (j : ℕ) :
    star (correction X j) = correction X j := by
  induction j with
  | zero => exact star_one _
  | succ j ih =>
    let A := correction X j
    have c : Commute A X := (central X (Commute.refl _) j).symm
    have d := Commute.one_right A
    have p := d.sub_right c
    have e := p.mul_right ((Commute.refl A).pow_right 4)
    rw [correction,star_mul,star_add,star_one,star_smul,show star (1/4:ℂ)=1/4 by norm_num,
      star_sub,star_one,star_mul,star_sub,star_one,star_pow,ih,h,
      (p.pow_left 4).eq]
    exact (d.add_right ((d.sub_right e).smul_right _)).symm.eq

theorem continuous (j : ℕ) : Continuous (fun A : Matrix ι ι ℂ => correction A j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [correction]
    fun_prop

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.factor
#print axioms XuGap.PowerTrace.loss
#print axioms XuGap.PowerTrace.step
#print axioms XuGap.PowerTrace.next
#print axioms XuGap.PowerTrace.power
#print axioms XuGap.PowerTrace.unit
#print axioms XuGap.PowerTrace.growth
#print axioms XuGap.PowerTrace.correction
#print axioms XuGap.PowerTrace.residual
#print axioms XuGap.PowerTrace.central
#print axioms XuGap.PowerTrace.hermitian
#print axioms XuGap.PowerTrace.continuous
