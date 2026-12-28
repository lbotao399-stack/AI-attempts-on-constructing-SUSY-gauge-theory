import Mathlib
namespace XuGap.ActualNativeGradientLocalization
noncomputable section
open scoped BigOperators
variable {I J D V:Type*} [Fintype I] [Fintype J] [Fintype D]
   [NormedAddCommGroup V] [NormedSpace ℝ V]

def circGradient (U:D→I→V→L[ℝ]V) (s:D→I→I) (u:I→V) (μ:D) (x:I) : V :=
  U μ x (u (s μ x))-u x

theorem gradient_localization (χ:J→I→ℝ) (hχ:∀ x,∑ j,(χ j x)^2=1)
    (U:D→I→V→L[ℝ]V) (s:D→I→I) (u:I→V)
    (hU:∀ μ x,‖U μ x‖≤1) (e:ℝ) (_he:0≤e)
    (hs:∀ μ, Function.Bijective (s μ))
    (hχd:∀ μ x,∑ j,(χ j (s μ x)-χ j x)^2≤e^2) :
    ∑ μ:D,∑ x:I,‖circGradient U s u μ x‖^2≤
      2*(∑ j:J,∑ μ:D,∑ x:I,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2)+
      2*(Fintype.card D:ℝ)*e^2*∑ x:I,‖u x‖^2 := by
  have hp (μ:D) (x:I) (j:J) :
      χ j x • circGradient U s u μ x =
      circGradient U s (fun y=>χ j y • u y) μ x -
      (χ j (s μ x)-χ j x) • U μ x (u (s μ x)) := by
    simp [circGradient,map_smul,smul_sub,sub_smul]
  have hpt (μ:D) (x:I) (j:J) :
      ‖χ j x • circGradient U s u μ x‖^2≤
        2*(‖circGradient U s (fun y=>χ j y • u y) μ x‖^2+
          (χ j (s μ x)-χ j x)^2*‖u (s μ x)‖^2) := by
    rw [hp]
    have h1:=norm_sub_le (circGradient U s (fun y=>χ j y • u y) μ x)
      ((χ j (s μ x)-χ j x) • U μ x (u (s μ x)))
    have h2:‖U μ x (u (s μ x))‖≤‖u (s μ x)‖:= (U μ x).le_of_opNorm_le (hU μ x) _ |>.trans_eq (one_mul _)
    calc
      _≤(‖circGradient U s (fun y=>χ j y • u y) μ x‖+
        ‖(χ j (s μ x)-χ j x) • U μ x (u (s μ x))‖)^2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
      _≤2*(‖circGradient U s (fun y=>χ j y • u y) μ x‖^2+
        ‖(χ j (s μ x)-χ j x) • U μ x (u (s μ x))‖^2):=by nlinarith [sq_nonneg (‖circGradient U s (fun y=>χ j y • u y) μ x‖-‖(χ j (s μ x)-χ j x) • U μ x (u (s μ x))‖)]
      _≤_:=by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        gcongr
  have hsum (μ:D) (x:I) :
      ‖circGradient U s u μ x‖^2≤2*(∑ j:J,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2)+
        2*e^2*‖u (s μ x)‖^2 := by
    calc
      _=∑ j:J,‖χ j x • circGradient U s u μ x‖^2:=by
        simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←Finset.sum_mul,hχ,one_mul]
      _≤∑ j:J,2*(‖circGradient U s (fun y=>χ j y • u y) μ x‖^2+
          (χ j (s μ x)-χ j x)^2*‖u (s μ x)‖^2):=Finset.sum_le_sum fun j _=>hpt μ x j
      _≤_:=by
        simp only [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
        nlinarith [mul_le_mul_of_nonneg_right (hχd μ x) (sq_nonneg ‖u (s μ x)‖)]
  have hshift (μ:D) : ∑ x:I,‖u (s μ x)‖^2=∑ x:I,‖u x‖^2 :=
    Fintype.sum_equiv (Equiv.ofBijective (s μ) (hs μ)) _ _ (fun _=>rfl)
  calc
    _≤∑ μ:D,∑ x:I, (2*(∑ j:J,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2)+
      2*e^2*‖u (s μ x)‖^2):=Finset.sum_le_sum fun μ _=>Finset.sum_le_sum fun x _=>hsum μ x
    _=_:=by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum, hshift,Finset.sum_const, nsmul_eq_mul]
      rw [show (∑ μ:D,∑ x:I,∑ j:J,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2)=
        ∑ j:J,∑ μ:D,∑ x:I,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2 by
          calc
            _ = ∑ μ:D,∑ j:J,∑ x:I,‖circGradient U s (fun y=>χ j y • u y) μ x‖^2 := by
              apply Finset.sum_congr rfl; intro μ hμ; exact Finset.sum_comm
            _ = _ := Finset.sum_comm]
      simp only [Finset.card_univ]
      ring

#print axioms gradient_localization
end
end XuGap.ActualNativeGradientLocalization
