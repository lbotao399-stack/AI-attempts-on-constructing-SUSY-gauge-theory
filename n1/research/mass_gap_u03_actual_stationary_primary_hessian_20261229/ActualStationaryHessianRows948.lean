import XuGap.ActualMagneticGraphBound

/-! Original fixed slice Hessian H=D* M D+κ Q*Q, with real or
complexified original incidence/predictor blocks on finite coordinate
subsets. Rooted exponential first moments follow from the actual
primitive matrices' row/column bounds at a stronger rate. -/
noncomputable section
namespace XuGap.ActualStationaryHessianRows948
open scoped Matrix BigOperators
open Matrix
variable {I J K X : Type*} [Fintype I] [Fintype J] [Fintype K]

def expWeight (d : X → X → ℝ) (a : ℝ) (x : I → X) (y : J → X) (i : I) (j : J) := Real.exp (a*d (x i) (y j))

def row (w : I → J → ℝ) (A : Matrix I J ℂ) (C : ℝ) : Prop := ∀ i, ∑ j,w i j*‖A i j‖≤C

def col (w : I → J → ℝ) (A : Matrix I J ℂ) (C : ℝ) : Prop := ∀ j, ∑ i,w i j*‖A i j‖≤C

omit [Fintype I] in
theorem row_product (d : X → X → ℝ) (a : ℝ) (ha : 0≤a)
    (ht : ∀ x y z,d x z≤d x y+d y z)
    (x : I→X) (y : J→X) (z : K→X) (A : Matrix I J ℂ) (B : Matrix J K ℂ)
    (C D : ℝ) (_hC : 0≤C) (hD : 0≤D)
    (hA : row (expWeight d a x y) A C) (hB : row (expWeight d a y z) B D) :
    row (expWeight d a x z) (A*B) (C*D) := by
  intro i
  have p (j:J) (k:K) : expWeight d a x z i k ≤ expWeight d a x y i j * expWeight d a y z j k := by
    unfold expWeight
    rw [←Real.exp_add,←mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht _ _ _) ha)
  calc
    _ ≤ ∑ k,∑ j,expWeight d a x z i k * ‖A i j*B j k‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.mul_apply,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
    _ ≤ ∑ k,∑ j,(expWeight d a x y i j * ‖A i j‖)*(expWeight d a y z j k * ‖B j k‖) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (p j k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = ∑ j,(expWeight d a x y i j * ‖A i j‖)*(∑ k,expWeight d a y z j k * ‖B j k‖) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ j,(expWeight d a x y i j * ‖A i j‖)*D := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hB j) (by unfold expWeight; positivity)
    _ = (∑ j,expWeight d a x y i j * ‖A i j‖)*D := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA i) hD

omit [Fintype J] in
theorem row_adjoint (d : X → X → ℝ) (a : ℝ) (hs : ∀ x y,d x y=d y x)
    (x : I→X) (y : J→X) (A : Matrix I J ℂ) (C : ℝ)
    (hA : col (expWeight d a x y) A C) : row (expWeight d a y x) Aᴴ C := by
  intro j
  unfold expWeight
  simp only [Matrix.conjTranspose_apply,norm_star]
  simpa [expWeight,hs (y j)] using hA j

omit [Fintype I] in
theorem col_adjoint (d : X → X → ℝ) (a : ℝ) (hs : ∀ x y,d x y=d y x)
    (x : I→X) (y : J→X) (A : Matrix I J ℂ) (C : ℝ)
    (hA : row (expWeight d a x y) A C) : col (expWeight d a y x) Aᴴ C := by
  intro i
  unfold expWeight
  simp only [Matrix.conjTranspose_apply,norm_star]
  simpa [expWeight,hs (x i)] using hA i

omit [Fintype K] in
theorem col_product (d : X → X → ℝ) (a : ℝ) (ha : 0≤a)
    (ht : ∀ x y z,d x z≤d x y+d y z) (hs : ∀ x y,d x y=d y x)
    (x : I→X) (y : J→X) (z : K→X) (A : Matrix I J ℂ) (B : Matrix J K ℂ)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hA : col (expWeight d a x y) A C) (hB : col (expWeight d a y z) B D) :
    col (expWeight d a x z) (A*B) (C*D) := by
  have q := row_product d a ha ht z y x Bᴴ Aᴴ D C hD hC
      (row_adjoint d a hs y z B D hB) (row_adjoint d a hs x y A C hA)
  have p := col_adjoint d a hs z x (Bᴴ*Aᴴ) (D*C) q
  simpa [Matrix.conjTranspose_mul,mul_comm D C] using p

variable {L : Type*} [Fintype L]

/-- Same actual matrix formula of primary tree-slice Hessian, before
inverse. This transfers actual primitive weighted bounds, not a
postulated uniform H bound. -/
theorem hessian_budget (d : X→X→ℝ) (a κ : ℝ) (ha : 0≤a) (hκ : 0≤κ)
    (ht : ∀ x y z,d x z≤d x y+d y z) (hs : ∀ x y,d x y=d y x)
    (x : I→X) (y : J→X) (z : L→X) (D : Matrix J I ℂ) (Q : Matrix L I ℂ)
    (M : Matrix J J ℂ) (A : Matrix I I ℂ) (hA : A=Dᴴ*M*D+(κ:ℂ) • (Qᴴ*Q))
    (Cd Cm Cq : ℝ) (hd : 0≤Cd) (hm : 0≤Cm) (hq : 0≤Cq)
    (hDr : row (expWeight d a y x) D Cd) (hDc : col (expWeight d a y x) D Cd)
    (hMr : row (expWeight d a y y) M Cm) (hMc : col (expWeight d a y y) M Cm)
    (hQr : row (expWeight d a z x) Q Cq) (hQc : col (expWeight d a z x) Q Cq) :
    row (expWeight d a x x) A (Cd*Cm*Cd+κ*(Cq*Cq)) ∧
    col (expWeight d a x x) A (Cd*Cm*Cd+κ*(Cq*Cq)) := by
  have r₁ := row_product d a ha ht x y y Dᴴ M Cd Cm hd hm (row_adjoint d a hs y x D Cd hDc) hMr
  have r₂ := row_product d a ha ht x y x (Dᴴ*M) D (Cd*Cm) Cd (by positivity) hd r₁ hDr
  have r₃ := row_product d a ha ht x z x Qᴴ Q Cq Cq hq hq (row_adjoint d a hs z x Q Cq hQc) hQr
  have c₁ := col_product d a ha ht hs x y y Dᴴ M Cd Cm hd hm (col_adjoint d a hs y x D Cd hDr) hMc
  have c₂ := col_product d a ha ht hs x y x (Dᴴ*M) D (Cd*Cm) Cd (by positivity) hd c₁ hDc
  have c₃ := col_product d a ha ht hs x z x Qᴴ Q Cq Cq hq hq (col_adjoint d a hs z x Q Cq hQr) hQc
  have term (i j:I) : expWeight d a x x i j * ‖A i j‖ ≤
    expWeight d a x x i j * ‖(Dᴴ*M*D) i j‖ + κ*(expWeight d a x x i j * ‖(Qᴴ*Q) i j‖) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have p := mul_le_mul_of_nonneg_left (norm_add_le ((Dᴴ*M*D) i j) ((κ:ℂ)*(Qᴴ*Q) i j)) (Real.exp_nonneg (a*d (x i) (x j)))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hκ] at p
    exact p.trans_eq (by unfold expWeight; ring)
  refine ⟨?_,?_⟩
  · intro i
    calc
      _ ≤ _ := Finset.sum_le_sum (fun j _=>term i j)
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum]
      _ ≤ _ := add_le_add (r₂ i) (mul_le_mul_of_nonneg_left (r₃ i) hκ)
  · intro j
    calc
      _ ≤ _ := Finset.sum_le_sum (fun i _=>term i j)
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum]
      _ ≤ _ := add_le_add (c₂ j) (mul_le_mul_of_nonneg_left (c₃ j) hκ)


theorem moment_budget (d : X→X→ℝ) (a : ℝ) (ha : 0<a) (_hd : ∀ x y,0≤d x y)
    (x : I→X) (A : Matrix I I ℂ) (M : ℝ)
    (hrow : row (expWeight d (2*a) x x) A M) (hcol : col (expWeight d (2*a) x x) A M) :
    (∀ i,∑ j,d (x i) (x j)*Real.exp (a*d (x i) (x j))*‖A i j‖≤M/a) ∧
    (∀ j,∑ i,d (x i) (x j)*Real.exp (a*d (x i) (x j))*‖A i j‖≤M/a) := by
  have point (i j:I) :
    d (x i) (x j)*Real.exp (a*d (x i) (x j))*‖A i j‖ ≤
      (1/a)*(expWeight d (2*a) x x i j*‖A i j‖) := by
    have h : a*d (x i) (x j) ≤ Real.exp (a*d (x i) (x j)) := by
      linarith [Real.add_one_le_exp (a*d (x i) (x j))]
    have p : d (x i) (x j) ≤ (1/a)*Real.exp (a*d (x i) (x j)) := by
      rw [one_div,mul_comm (a⁻¹)]
      exact (le_div_iff₀ ha).mpr (by nlinarith only [h])
    have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p (Real.exp_nonneg (a*d (x i) (x j)))) (norm_nonneg (A i j))
    refine q.trans_eq ?_
    unfold expWeight
    rw [show 2*a*d (x i) (x j)=a*d (x i) (x j)+a*d (x i) (x j) by ring,Real.exp_add]
    ring
  refine ⟨?_,?_⟩
  · intro i
    calc
      _ ≤ ∑ j,(1/a)*(expWeight d (2*a) x x i j*‖A i j‖) := Finset.sum_le_sum fun j _=>point i j
      _ ≤ _ := by rw [←Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hrow i) (by positivity)).trans_eq (by ring)
  · intro j
    calc
      _ ≤ ∑ i,(1/a)*(expWeight d (2*a) x x i j*‖A i j‖) := Finset.sum_le_sum fun i _=>point i j
      _ ≤ _ := by rw [←Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hcol j) (by positivity)).trans_eq (by ring)

end XuGap.ActualStationaryHessianRows948
end

#print axioms XuGap.ActualStationaryHessianRows948.row_product
#print axioms XuGap.ActualStationaryHessianRows948.row_adjoint
#print axioms XuGap.ActualStationaryHessianRows948.col_product
#print axioms XuGap.ActualStationaryHessianRows948.moment_budget

#print axioms XuGap.ActualStationaryHessianRows948.hessian_budget
