import SigmaCoefficients
import Paper.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact axial selection at each regular gauge field

The variables in the insertions are the unaveraged σ variables of Paper.fiber.
Sites need not be distinct. In particular no contact terms are discarded.
-/
namespace Paper.Occupied
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem axial_site (α : ℝ) :
    (siteRotation α : FieldOp N) =
      diagonal fun p => Complex.exp (I * α * (chirality p : ℂ)) := by
  unfold siteRotation
  rw [five_diagonal,← diagonal_smul]
  refine (Matrix.exp_diagonal _).trans (congrArg _ ?_)
  funext p
  refine (Pi.coe_exp _ p).trans ?_
  simp only [Pi.smul_apply,smul_eq_mul,Complex.exp_eq_exp_ℂ]

theorem axial_bilinear (α : ℝ) (x : Lattice N) (u : Bool) :
    subst (siteRotation α) (plainBilinear x u) =
      Complex.exp (I * α * (2 * (if u then 1 else -1 : ℂ))) • plainBilinear x u := by
  have g (p : Component N) :
      subst (siteRotation α) (gluino p) = Complex.exp (I * α * (chirality p : ℂ)) • gluino p := by
    change subst _ (gen p) = _ • gen p
    rw [axial_site,subst_diagonal]
  unfold plainBilinear
  simp only [map_sum,map_smul,map_mul,g,smul_mul_smul_comm,smul_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← Complex.exp_add]
  fin_cases s <;> fin_cases t <;> cases u <;>
    simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,chirality] <;>
    ring_nf

private theorem axial_mul {A B : Grassmann N} {q r : ℂ}
    (ha : ∀ α : ℝ, subst (siteRotation α) A = Complex.exp (I * α * q) • A)
    (hb : ∀ α : ℝ, subst (siteRotation α) B = Complex.exp (I * α * r) • B)
    (α : ℝ) :
    subst (siteRotation α) (A*B) = Complex.exp (I * α * (q+r)) • (A*B) := by
  rw [map_mul,ha,hb,smul_mul_smul_comm,mul_add,Complex.exp_add]

theorem axial_product (v : List (Lattice N × Bool)) (α : ℝ) :
    subst (siteRotation α) (v.map fun p => plainBilinear p.1 p.2).prod =
      Complex.exp (I * α * (2 * (v.map fun p => (if p.2 then 1 else -1 : ℂ)).sum)) •
        (v.map fun p => plainBilinear p.1 p.2).prod := by
  induction v generalizing α with
  | nil => simp
  | cons p v ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons,mul_add (2:ℂ)]
    exact axial_mul (fun t => axial_bilinear t p.1 p.2) ih α

variable (cut : Lattice N) (U : GaugeField N) (h : Regular U)

include h in
/-- Differentiate both characters at zero after cancelling the nonzero insertion. -/
theorem axial_character (A : Grassmann N) (q : ℂ)
    (ha : ∀ α : ℝ, subst (siteRotation α) A = Complex.exp (I * α * q) • A)
    (hne : fiber cut U A ≠ 0) : latticeIndex cut U = q := by
  have he : (fun α : ℝ => Complex.exp (I * α * latticeIndex cut U)) =
      (fun α : ℝ => Complex.exp (I * α * q)) := by
    funext α
    have hr := fiber_rotation cut U h α A
    rw [ha,map_smul,smul_eq_mul] at hr
    exact mul_right_cancel₀ hne hr.symm
  have hd (z : ℂ) : HasDerivAt (fun α : ℝ => Complex.exp (I * α * z)) (I * z) 0 := by
    have ht : HasDerivAt (fun α : ℝ => I * (α:ℂ) * z) (I * z) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul I).mul_const z)
    simpa using ht.cexp
  have hh := hd (latticeIndex cut U)
  rw [he] at hh
  exact mul_left_cancel₀ Complex.I_ne_zero (hh.unique (hd q))

include h in
theorem axial_product_zero (v : List (Lattice N × Bool))
    (hne : latticeIndex cut U ≠ 2 * (v.map fun p => (if p.2 then 1 else -1 : ℂ)).sum) :
    fiber cut U (v.map fun p => plainBilinear p.1 p.2).prod = 0 :=
  Classical.byContradiction fun hv => hne (axial_character cut U h _ _ (axial_product v) hv)

include h in
theorem axial_ordered_zero {j : ℕ} (x : Fin j → Lattice N) (u : Fin j → Bool)
    (hne : latticeIndex cut U ≠ 2 * ∑ i, (if u i then 1 else -1 : ℂ)) :
    fiber cut U (List.ofFn fun i => plainBilinear (x i) (u i)).prod = 0 := by
  have e := axial_product_zero cut U h (List.ofFn fun i => (x i,u i))
  simp only [List.map_ofFn,Function.comp_def,List.sum_ofFn] at e
  exact e hne

theorem axial_charge_form :
    form (onSpin (N:=N) chargeConj) =
      (1/2:ℂ) • ∑ x : Lattice N, (plainBilinear x true + plainBilinear x false) := by
  have he : chargeConj * ((1/2:ℂ) • (1 + (1:ℂ) • gammaFive)) +
      chargeConj * ((1/2:ℂ) • (1 + (-1:ℂ) • gammaFive)) = chargeConj := by
    rw [← mul_add]
    have hp : (1/2:ℂ) • (1 + (1:ℂ) • gammaFive) +
        (1/2:ℂ) • (1 + (-1:ℂ) • gammaFive) = 1 := by module
    rw [hp,mul_one]
  rw [chargeForm_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [plainBilinear,ite_true,Bool.false_eq_true,ite_false,← Finset.sum_add_distrib,
    ← add_smul,← Matrix.add_apply,he]

private theorem axial_charge_factor (j : ℕ) (A : Grassmann N)
    (hn : fiber cut U (form (onSpin chargeConj)^(j+1) * A) ≠ 0) :
    ∃ (x : Lattice N) (u : Bool),
      fiber cut U (form (onSpin chargeConj)^j * (plainBilinear x u * A)) ≠ 0 := by
  by_contra he
  have hz (x : Lattice N) (u : Bool) :
      fiber cut U (form (onSpin chargeConj)^j * (plainBilinear x u * A)) = 0 :=
    Classical.byContradiction fun hne => he ⟨x,u,hne⟩
  apply hn
  have hd : form (onSpin chargeConj)^(j+1) * A =
      form (onSpin chargeConj)^j *
        (((1/2:ℂ) • ∑ x : Lattice N, (plainBilinear x true + plainBilinear x false)) * A) := by
    rw [← axial_charge_form,pow_succ,mul_assoc]
  rw [hd]
  simp only [smul_mul_assoc,Finset.sum_mul,add_mul,mul_smul_comm,Finset.mul_sum,mul_add,
    map_smul,map_sum,map_add,hz,add_zero,Finset.sum_const_zero,smul_zero]

include h in
/-- Each source insertion contributes either +2 or −2. An arbitrary
additional axial eigenvector stays at the right of the ordered word. -/
theorem axial_marked_support (j : ℕ) (A : Grassmann N) (q : ℂ)
    (ha : ∀ α : ℝ, subst (siteRotation α) A = Complex.exp (I * α * q) • A)
    (hn : fiber cut U (form (onSpin chargeConj)^j * A) ≠ 0) :
    ∃ l : ℕ, l ≤ j ∧ latticeIndex cut U = 2 * ((j:ℂ) - 2*l) + q := by
  induction j generalizing A q with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact ⟨0,le_rfl,by simpa using axial_character cut U h A q ha hn⟩
  | succ j ih =>
    obtain ⟨x,u,hx⟩ := axial_charge_factor cut U j A hn
    obtain ⟨l,hl,he⟩ := ih _ _ (axial_mul (fun α => axial_bilinear α x u) ha) hx
    cases u with
    | false =>
      refine ⟨l+1,Nat.succ_le_succ hl,?_⟩
      rw [he]
      simp only [Bool.false_eq_true,ite_false,Nat.cast_succ]
      ring
    | true =>
      refine ⟨l,hl.trans (Nat.le_succ j),?_⟩
      rw [he]
      simp only [ite_true,Nat.cast_succ]
      ring

include h in
theorem axial_sigma_support (j : ℕ) (hn : fiber cut U (form (onSpin chargeConj)^j) ≠ 0) :
    ∃ l : ℕ, l ≤ j ∧ latticeIndex cut U = 2 * ((j:ℂ) - 2*l) := by
  simpa only [add_zero] using axial_marked_support cut U h j 1 0
    (by intro α; simp) (by rwa [mul_one])

include h in
theorem axial_mass_support (j : ℕ) (hj : (massPoly cut U).coeff j ≠ 0) :
    ∃ l : ℕ, l ≤ j ∧ latticeIndex cut U = 2 * ((j:ℂ) - 2*l) := by
  have hd := (Polynomial.le_natDegree_of_ne_zero hj).trans
    (mass_degree cut U h (massPoly_eval cut U))
  apply axial_sigma_support cut U h j
  rw [sigma_coeff cut U h j hd]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j) sigmaConstant_ne)
    (Complex.ofReal_ne_zero.mpr hj)

include h in
theorem axial_mass_zero (j : ℕ)
    (hn : ¬ ∃ l : ℕ, l ≤ j ∧ latticeIndex cut U = 2 * ((j:ℂ) - 2*l)) :
    (massPoly cut U).coeff j = 0 :=
  Classical.byContradiction fun hj => hn (axial_mass_support cut U h j hj)

include h in
theorem axial_mass_order {k : ℤ} (hk : latticeIndex cut U = 4*k) (j : ℕ)
    (hj : (massPoly cut U).coeff j ≠ 0) : 2*k.natAbs ≤ j := by
  obtain ⟨l,hl,he⟩ := axial_mass_support cut U h j hj
  rw [hk] at he
  have hz : 4*k = 2*((j:ℤ) - 2*l) := by exact_mod_cast he
  omega

include h in
/-- Pointwise comparison at a smaller mass in a fixed index sector.
There is no division by the massless vacuum. -/
theorem axial_mass_scale {k : ℤ} (hk : latticeIndex cut U = 4*k)
    {s m : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hm : 0 ≤ m) :
    ‖gluinoIntegral cut U (s*m) 0‖ ≤ s^(2*k.natAbs) * ‖gluinoIntegral cut U m 0‖ := by
  rw [massPoly_norm cut U h (mul_nonneg hs hm),massPoly_norm cut U h hm,
    Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hz : (massPoly cut U).coeff j = 0
  · simp [hz]
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs1
    (axial_mass_order cut U h hk j hz)) (mul_nonneg (massPoly_nonneg cut U h j) (pow_nonneg hm j))

include h in
theorem axial_mass_bound {k : ℤ} (hk : latticeIndex cut U = 4*k)
    {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    ‖gluinoIntegral cut U m 0‖ ≤ m^(2*k.natAbs) := by
  have e : ‖gluinoIntegral cut U 1 0‖ = 1 := by
    rw [gluinoIntegral,massive_one,mul_one,add_zero,div_self charge_ne,norm_one]
  simpa only [mul_one,e] using axial_mass_scale cut U h hk hm hm1 zero_le_one

include h in
theorem axial_mass_slope {k : ℤ} (hk : latticeIndex cut U = 4*k)
    {m : ℝ} (hm : 0 ≤ m) :
    2 * (k.natAbs:ℝ) * (massPoly cut U).eval m ≤ m * (massPoly cut U).derivative.eval m := by
  let P := massPoly cut U
  have hd : P.derivative.eval m =
      ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * (j:ℝ) * m^(j-1) := by
    rw [Polynomial.derivative_eval,P.sum_over_range' _ _ (Nat.lt_succ_self _)]
    simp
  change 2 * (k.natAbs:ℝ) * P.eval m ≤ m * P.derivative.eval m
  rw [hd,Polynomial.eval_eq_sum_range,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hz : P.coeff j = 0
  · simp [hz]
  have hj : 2 * (k.natAbs:ℝ) ≤ j := by exact_mod_cast axial_mass_order cut U h hk j hz
  refine (mul_le_mul_of_nonneg_right hj
    (mul_nonneg (massPoly_nonneg cut U h j) (pow_nonneg hm j))).trans_eq ?_
  cases j with
  | zero => simp
  | succ j => rw [Nat.succ_sub_one,pow_succ]; ring

end
end Paper.Occupied
