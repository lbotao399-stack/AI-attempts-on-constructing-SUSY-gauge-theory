import GroundPeriod

/-!
# Equality of the reflected and original sampled Gram matrices
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.MagneticSpin947 (gamma)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticDiracAnticommutator947 (D)
open XuGap.MagneticNegativeFlux947 (negativeD)
open XuGap.NativeGridStep947 (nativeSample)
open XuGap.NativeGridCells947 (corner)
open XuGap.NativeGridChargedGram947
variable {n : ℕ}

def nativeIndex (n : ℕ) : Site n ≃ XuGap.NativeGridCells947.Site n where
  toFun := coord
  invFun z := (z 0,z 1,z 2,z 3)
  left_inv _ := rfl
  right_inv z := by funext i; fin_cases i <;> rfl

def reverseSite (n : ℕ) [NeZero n] : Equiv.Perm (Site n) where
  toFun x := (x.1,x.2.1,-x.2.2.1,x.2.2.2)
  invFun x := (x.1,x.2.1,-x.2.2.1,x.2.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem reverse_coord [NeZero n] (j : Fin n) :
    ((-j).val:ℝ)/(n:ℝ) = if j.val=0 then -(j.val/(n:ℝ)) else -(j.val/(n:ℝ))+1 := by
  rw [Fin.coe_neg]
  by_cases h : j.val = 0
  · simp [h]
  · rw [if_neg h,Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos n) (Nat.pos_of_ne_zero h)),
      Nat.cast_sub j.isLt.le]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
    ring

theorem reverse_corner [NeZero n] (x : Site n) :
    vertex (reverseSite n x) =
      if x.2.2.1.val=0 then reflected (vertex x) else reflected (vertex x)+e 2 := by
  funext i
  rw [ite_apply]
  fin_cases i
  · simp [vertex,coord,reverseSite,reflected,e,Pi.single_apply]
  · simp [vertex,coord,reverseSite,reflected,e,Pi.single_apply]
  · simpa [vertex,coord,reverseSite,reflected,e,Pi.single_apply] using reverse_coord x.2.2.1
  · simp [vertex,coord,reverseSite,reflected,e,Pi.single_apply]

theorem corner_gram (f g : Vec → Fiber) :
    ⟪sample n f,sample n g⟫_ℂ =
      ∑ x : Site n, ((1:ℝ)/n^2)^2 • ⟪f (vertex x),g (vertex x)⟫_ℂ := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  change ⟪(n:ℝ)⁻¹^2 • f (vertex x),(n:ℝ)⁻¹^2 • g (vertex x)⟫_ℂ = _
  conv_lhs => rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  rw [inner_smul_real_left,inner_smul_real_right,smul_smul,one_div,inv_pow,pow_two ((n:ℝ)^2)⁻¹]

theorem reflected_gram [NeZero n] {f g : Vec → Spin} {c : Vec → ℂ}
    (p : ∀ x, f (x+e 2) = c x • f x) (q : ∀ x, g (x+e 2) = c x • g x)
    (unit : ∀ x, ‖c x‖=1) {a : Fin 3 → ℂ} (norm : (∑ j, star (a j)*a j) = 1) :
    ⟪sample n (colored a f),sample n (colored a g)⟫_ℂ =
      ∑ i, ⟪nativeSample n f i,nativeSample n g i⟫_ℂ := by
  rw [corner_gram]
  apply Fintype.sum_equiv ((reverseSite n).trans (nativeIndex n))
  intro x
  change _ = ⟪((1:ℝ)/n^2) • f (vertex (reverseSite n x)),
    ((1:ℝ)/n^2) • g (vertex (reverseSite n x))⟫_ℂ
  conv_rhs => rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  rw [inner_smul_real_left,inner_smul_real_right,smul_smul,←pow_two,colored,colored,
    tint_inner,norm,one_mul,reverse_corner]
  split
  · rfl
  · rw [p,q,inner_smul_left,inner_smul_right,←mul_assoc,←Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq,unit,one_pow,Complex.ofReal_one,one_mul]

theorem positive_normal : (∑ j, star (upper j)*upper j) = 1 := by
  rw [upper,color_isometry]
  simp
theorem negative_normal : (∑ j, star (lowerColor j)*lowerColor j) = 1 := by
  rw [lowerColor,color_isometry]
  simp

theorem positive_gram (r s : Residue) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n],
      ‖(if r=s then (1:ℂ) else 0) - ⟪sample n (positiveColumn r),sample n (positiveColumn s)⟫_ℂ‖ ≤
        C/(n:ℝ) := by
  obtain ⟨C,b,h⟩ := positive_actual_sample_gram 1 2 (by norm_num) (by norm_num) r s
  refine ⟨C,b,?_⟩
  intro n _
  rw [positiveColumn,positiveColumn,reflected_gram (positiveGroundCover_seam _ _ _ _ _ 2)
    (positiveGroundCover_seam _ _ _ _ _ 2)
    (XuGap.MagneticPhysicalSeam947.phase_norm 1 2 2) positive_normal]
  exact h n (NeZero.pos n)

theorem negative_gram (r s : Residue) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n],
      ‖(if r=s then (1:ℂ) else 0) - ⟪sample n (negativeColumn r),sample n (negativeColumn s)⟫_ℂ‖ ≤
        C/(n:ℝ) := by
  obtain ⟨C,b,h⟩ := negative_actual_sample_gram 1 2 (by norm_num) (by norm_num) r s
  refine ⟨C,b,?_⟩
  intro n _
  have norm (x : Vec) : ‖negativePhase 1 2 2 x‖ = 1 := by
    simp [negativePhase,XuGap.MagneticPhysicalSeam947.phase_norm]
  rw [negativeColumn,negativeColumn,reflected_gram (negativeGroundCover_seam _ _ _ _ _ 2)
    (negativeGroundCover_seam _ _ _ _ _ 2) norm negative_normal]
  exact h n (NeZero.pos n)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.reverse_coord
#print axioms XuGap.MagneticGrid.reverse_corner
#print axioms XuGap.MagneticGrid.corner_gram
#print axioms XuGap.MagneticGrid.reflected_gram
#print axioms XuGap.MagneticGrid.positive_normal
#print axioms XuGap.MagneticGrid.negative_normal
#print axioms XuGap.MagneticGrid.positive_gram
#print axioms XuGap.MagneticGrid.negative_gram
