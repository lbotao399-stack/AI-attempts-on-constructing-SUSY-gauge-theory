import GoT.Compat
import GoT.Lib.Terms
import GoT.Stmt.FieldTranslation
import GoT.Stmt.RealFormDense
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.AdjointAlgebra
import GoT.Stmt.RotationCovariance
import GoT.Stmt.StaticField
import GoT.Sanity

/-! # Lemmas on labels, from the statement review -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT
variable {T : Theory}

theorem eq_of_field (h : Core T) {V W : T.L} (e : ∀ f : Test, T.field V f = T.field W f) : V = W := by
  rw [← sub_eq_zero]
  exact h.field_injective _ fun f _ => by rw [map_sub, LinearMap.sub_apply, e, sub_self]

/-- the derivative of a test function -/
def dt (μ : Fin 4) (f : Test) : Test := LineDeriv.lineDerivOp (EuclideanSpace.single μ (1:ℝ)) f

theorem dt_apply (μ) (f : Test) (x) : dt μ f x = fderiv ℝ f x (EuclideanSpace.single μ 1) := by
  exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _

theorem field_dt (h : Core T) (μ V) (f : Test) :
    T.field (T.der μ V) f = (if μ = 0 then -I else -1 : ℂ) • T.field V (dt μ f) :=
  h.field_der V μ f _ (dt_apply μ f)

/-- lift of `lor` to smooth vectors -/
def lo (T : Theory) (A : SL2) : Module.End ℂ T.U.smooth where
  toFun v := ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

theorem lo_mul (A B : SL2) : lo T (A * B) = lo T A * lo T B := by
  ext v; simp [lo]

theorem lo_one : lo T 1 = 1 := by ext v; simp [lo]

theorem lorentz_inv (A : SL2) (x : E4) : lorentz A⁻¹ (lorentz A x) = x := by
  have mi : Function.Injective mink := by
    intro x y e
    have a := congrFun (congrFun e 0) 0
    have b := congrFun (congrFun e 0) 1
    have c := congrFun (congrFun e 1) 1
    simp [mink, pauli, Fin.sum_univ_four, Complex.ext_iff] at a b c
    ext i
    fin_cases i <;> simp <;> linarith
  apply mi
  rw [mink_lorentz, mink_lorentz]
  have k : (A⁻¹).1 * A.1 = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel A)
  have k' : A.1ᴴ * (A⁻¹).1ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, k, Matrix.conjTranspose_one]
  calc _ = ((A⁻¹).1 * A.1) * mink x * (A.1ᴴ * (A⁻¹).1ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [k, k']; simp

/-- pulled back test function -/
def pb (A : SL2) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.ofLinear (lorentz A⁻¹) (lorentz A)
      (by ext1 x; exact lorentz_inv A x)
      (by ext1 x; have := lorentz_inv A⁻¹ x; rw [inv_inv] at this; exact this)).toContinuousLinearEquiv) f

theorem lor_field (h : Core T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) (f : Test) :
    lo T A * T.field V f = T.field (T.rot (A, A') V) (pb A f) * lo T A := by
  ext v
  refine h.field_lor V A A' f (pb A f) hA (fun x => ?_) v
  change f (lorentz A⁻¹ (lorentz A x)) = f x
  rw [lorentz_inv]

theorem pb_surj (A : SL2) (f : Test) : pb A (pb A⁻¹ f) = f := by
  ext x
  change f (lorentz A⁻¹⁻¹ (lorentz A⁻¹ x)) = f x
  rw [lorentz_inv]

theorem lo_cancel (A : SL2) {X Y : Module.End ℂ T.U.smooth} (e : X * lo T A = Y * lo T A) : X = Y := by
  have := congrArg (· * lo T A⁻¹) e
  simpa only [mul_assoc, ← lo_mul, mul_inv_cancel, lo_one, mul_one] using this

/-- two labels agree if their rotated fields do -/
theorem eq_of_lor (h : Core T) (A : SL2) {V W : T.L}
    (e : ∀ f : Test, T.field V (pb A f) * lo T A = T.field W (pb A f) * lo T A) : V = W :=
  eq_of_field h fun f => by rw [← pb_surj A f]; exact lo_cancel A (e _)

theorem lo_Q (h : Core T) (A : SL2) (α) : lo T A * T.Q α = ∑ β, (A⁻¹).1 α β • (T.Q β * lo T A) := by
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
  exact h.charge_lor A α v

theorem ext_inner_smooth {v w : T.U.smooth}
    (e : ∀ u : T.U.smooth, ⟪(u : T.H), (v : T.H)⟫_ℂ = ⟪(u : T.H), (w : T.H)⟫_ℂ) : v = w := by
  rw [← sub_eq_zero]
  have := e (v - w)
  rw [← sub_eq_zero, ← inner_sub_right, ← Submodule.coe_sub, inner_self_eq_zero] at this
  exact Subtype.ext this

theorem lo_adj (A : SL2) (v w : T.U.smooth) :
    ⟪((lo T A w : T.U.smooth) : T.H), (v : T.H)⟫_ℂ = ⟪(w : T.H), ((lo T A⁻¹ v : T.U.smooth) : T.H)⟫_ℂ := by
  change ⟪T.U.lor A w, (v : T.H)⟫_ℂ = ⟪(w : T.H), T.U.lor A⁻¹ v⟫_ℂ
  rw [← (T.U.lor A⁻¹).inner_map_map (T.U.lor A w) v]
  congr 1
  simp

theorem lo_Qb (h : Core T) (A : SL2) (α) :
    lo T A * T.Qb α = ∑ β, conj ((A⁻¹).1 α β) • (T.Qb β * lo T A) := by
  have k : T.Qb α = ∑ β, conj ((A⁻¹).1 α β) • (lo T A⁻¹ * (T.Qb β * lo T A)) := by
    refine LinearMap.ext fun v => ext_inner_smooth fun u => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      inner_sum, inner_smul_right, Module.End.mul_apply]
    rw [h.charge_star]
    have q := congrArg (fun X : Module.End ℂ T.U.smooth => X u) (lo_Q h A α)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply] at q
    have q' : ⟪((lo T A (T.Q α u) : T.U.smooth) : T.H), ((lo T A v : T.U.smooth) : T.H)⟫_ℂ =
      ⟪((T.Q α u : T.U.smooth) : T.H), (v : T.H)⟫_ℂ := (T.U.lor A).inner_map_map _ _
    rw [← q', q]
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left, ← lo_adj]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ => by rw [h.charge_star]; ring
  conv_lhs => rw [k]
  simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc, ← lo_mul, mul_inv_cancel, lo_one, one_mul]

theorem conj_neg_one : (-1 : SL2).1 = ((-1 : SL2).1).map conj := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem par_par (V) : T.par (T.par V) = V := by
  rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by
    ext <;> simp
  rw [this]; simp

theorem par_rot (g : SL2 × SL2) (V) : T.par (T.rot g V) = T.rot g (T.par V) := by
  rw [Theory.par, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  obtain ⟨a, b⟩ := g
  ext <;> simp

theorem inv_neg_one : ((-1 : SL2)⁻¹).1 = -1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- Lorentz covariance of the variation, for both charges -/
theorem rot_δ (h : Core T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (α V) :
    T.rot (A, A') (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, A') V) := by
  refine eq_of_lor h A fun f => ?_
  rw [← lor_field h A A' hA, ← (h.variation α V f).1, mul_sub, ← mul_assoc, ← mul_assoc, lo_Q h,
    lor_field h A A' hA, mul_assoc _ (lo T A), lo_Q h, ← par_rot]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← (h.variation _ _ _).1,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub,
    Finset.sum_sub_distrib, mul_assoc, lor_field h A A' hA]

theorem inv_map_conj (A A' : SL2) (hA : A'.1 = A.1.map conj) (i j) :
    (A'⁻¹).1 i j = conj ((A⁻¹).1 i j) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, hA]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem rot_δb (h : Core T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (α V) :
    T.rot (A, A') (T.δb α V) = ∑ β, (A'⁻¹).1 α β • T.δb β (T.rot (A, A') V) := by
  simp only [inv_map_conj A A' hA]
  refine eq_of_lor h A fun f => ?_
  rw [← lor_field h A A' hA, ← (h.variation α V f).2, mul_sub, ← mul_assoc, ← mul_assoc, lo_Qb h,
    lor_field h A A' hA, mul_assoc _ (lo T A), lo_Qb h, ← par_rot]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← (h.variation _ _ _).2,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub,
    Finset.sum_sub_distrib, mul_assoc, lor_field h A A' hA]

theorem par_δ (h : Core T) (α V) : T.par (T.δ α V) = -T.δ α (T.par V) := by
  have := rot_δ h (-1) (-1) conj_neg_one α V
  rw [inv_neg_one] at this
  fin_cases α <;> simpa [Fin.sum_univ_two, Theory.par] using this

theorem par_δb (h : Core T) (α V) : T.par (T.δb α V) = -T.δb α (T.par V) := by
  have := rot_δb h (-1) (-1) conj_neg_one α V
  rw [inv_neg_one] at this
  fin_cases α <;> simpa [Fin.sum_univ_two, Theory.par] using this

theorem lorentz_neg_one (x) : lorentz (-1) x = x := by
  have m : (-1 : SL2)⁻¹ = -1 := by ext i j; rw [inv_neg_one]; simp
  have := lorentz_inv (-1) x
  rw [m] at this
  have e : lorentz (-1) (lorentz (-1) x) = lorentz (-1) x := by
    ext μ
    change ((pauli μ * ((-1 : SL2).1 * mink (lorentz (-1) x) * (-1 : SL2).1ᴴ)).trace / 2).re = 
      ((pauli μ * ((-1 : SL2).1 * mink x * (-1 : SL2).1ᴴ)).trace / 2).re
    rw [mink_lorentz]; simp
  rw [← e, this]

theorem par_field (h : Core T) (V) (f : Test) :
    lo T (-1) * T.field V f = T.field (T.par V) f * lo T (-1) := by
  ext v
  exact h.field_lor V (-1) (-1) f f conj_neg_one (fun x => by rw [lorentz_neg_one]) v

theorem par_der (h : Core T) (μ V) : T.par (T.der μ V) = T.der μ (T.par V) :=
  eq_of_field h fun f => lo_cancel (-1) (by
    rw [← par_field h, field_dt h, field_dt h, mul_smul_comm, par_field h, smul_mul_assoc])

theorem dt_comm (μ ν f) : dt μ (dt ν f) = dt ν (dt μ f) := by
  ext x
  have k (a b : Fin 4) : dt a (dt b f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) := by
    rw [dt_apply]
    have : (dt b f : E4 → ℂ) = fun y => fderiv ℝ f y (EuclideanSpace.single b 1) := funext (dt_apply b f)
    rw [this]
    have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [k, k]
  exact ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem ring_anti {R : Type*} [Ring R] (a b f p : R) :
    (a * (b * f - p * b) - (-(b * p - f * b)) * a) + (b * (a * f - p * a) - (-(a * p - f * a)) * b) =
      (a * b + b * a) * f - f * (a * b + b * a) := by noncomm_ring

theorem alg_mixed {R : Type*} [Ring R] [Algebra ℂ R] (a : ℂ) (c : Fin 4 → ℂ) (P : Fin 4 → R) (f : R) :
    a • ∑ μ, -(c μ • (P μ * f - f * P μ)) =
      (-a • ∑ μ, c μ • P μ) * f - f * (-a • ∑ μ, c μ • P μ) := by
  simp only [Fin.sum_univ_four, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  module

theorem two_δδ (h : Core T) (α β V) (f : Test) : T.field (T.δ α (T.δ β V)) f =
    T.Q α * (T.Q β * T.field V f - T.field (T.par V) f * T.Q β) -
      (-(T.Q β * T.field (T.par V) f - T.field V f * T.Q β)) * T.Q α := by
  rw [← (h.variation α _ f).1, par_δ h, map_neg, ← (h.variation β V f).1]
  congr 2
  change -(T.field (T.δ β (T.par V)) f) = _
  rw [← (h.variation β _ f).1, par_par]
theorem two_bb (h : Core T) (α β V) (f : Test) : T.field (T.δb α (T.δb β V)) f =
    T.Qb α * (T.Qb β * T.field V f - T.field (T.par V) f * T.Qb β) -
      (-(T.Qb β * T.field (T.par V) f - T.field V f * T.Qb β)) * T.Qb α := by
  rw [← (h.variation α _ f).2, par_δb h, map_neg, ← (h.variation β V f).2]
  congr 2
  change -(T.field (T.δb β (T.par V)) f) = _
  rw [← (h.variation β _ f).2, par_par]
theorem two_δb (h : Core T) (α β V) (f : Test) : T.field (T.δ α (T.δb β V)) f =
    T.Q α * (T.Qb β * T.field V f - T.field (T.par V) f * T.Qb β) -
      (-(T.Qb β * T.field (T.par V) f - T.field V f * T.Qb β)) * T.Q α := by
  rw [← (h.variation α _ f).1, par_δb h, map_neg, ← (h.variation β V f).2]
  congr 2
  change -(T.field (T.δb β (T.par V)) f) = _
  rw [← (h.variation β _ f).2, par_par]
theorem two_bδ (h : Core T) (α β V) (f : Test) : T.field (T.δb α (T.δ β V)) f =
    T.Qb α * (T.Q β * T.field V f - T.field (T.par V) f * T.Q β) -
      (-(T.Q β * T.field (T.par V) f - T.field V f * T.Q β)) * T.Qb α := by
  rw [← (h.variation α _ f).2, par_δ h, map_neg, ← (h.variation β V f).1]
  congr 2
  change -(T.field (T.δ β (T.par V)) f) = _
  rw [← (h.variation β _ f).1, par_par]

theorem Qb_anti (h : Core T) (α β) : T.Qb α * T.Qb β + T.Qb β * T.Qb α = 0 := by
  refine LinearMap.ext fun v => ext_inner_smooth fun u => ?_
  have := congrArg (fun X : Module.End ℂ T.U.smooth => ⟪((X u : T.U.smooth) : T.H), (v : T.H)⟫_ℂ)
    (h.charge_anti α β)
  simp only [LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_left,
    inner_add_right, h.charge_star, neg_neg, LinearMap.zero_apply, Submodule.coe_zero,
    inner_zero_left, inner_zero_right] at this ⊢
  rw [add_comm]; exact this

/-- LabelAlgebra from FieldTranslation -/
theorem labelAlgebra (F : Stmt.FieldTranslation) : Stmt.LabelAlgebra := fun T h => by
  refine ⟨par_par, fun α V => ⟨par_δ h α V, par_δb h α V⟩, par_der h, fun α β V => ?_, fun α β V => ?_,
    fun α β V => ?_, fun α μ V => ⟨?_, ?_⟩, fun μ ν V => ?_⟩
  · refine eq_of_field h fun f => ?_
    rw [map_add, map_zero, LinearMap.zero_apply]
    change T.field _ f + T.field _ f = 0
    rw [two_δδ h, two_δδ h]
    refine (ring_anti _ _ _ _).trans ?_
    rw [h.charge_anti]; simp
  · refine eq_of_field h fun f => ?_
    rw [map_add, map_zero, LinearMap.zero_apply]
    change T.field _ f + T.field _ f = 0
    rw [two_bb h, two_bb h]
    refine (ring_anti _ _ _ _).trans ?_
    rw [Qb_anti h]; simp
  · refine eq_of_field h fun f => ?_
    rw [map_add, map_smul]
    change T.field _ f + T.field _ f = (T.a : ℂ) • T.field _ f
    rw [two_δb h, two_bδ h]
    refine (ring_anti _ _ _ _).trans ?_
    rw [h.charge_mixed]
    refine (alg_mixed _ _ _ _).symm.trans ?_
    congr 1
    have t : T.field (T.dd α β V) f = ∑ μ, tm μ α β • T.field (T.der μ V) f := by
      simp [Theory.dd, LinearMap.sum_apply]
    rw [t]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have q := F T h μ V f
    refine (congrArg (fun X => -(pauli μ α β • X)) q).trans ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    fin_cases μ <;> simp [tm, pauli] <;> ring
  · refine eq_of_field h fun f => ?_
    rw [← (h.variation _ _ _).1, par_der h, field_dt h, field_dt h, field_dt h, ← (h.variation _ _ _).1,
      smul_sub, mul_smul_comm, smul_mul_assoc]
  · refine eq_of_field h fun f => ?_
    rw [← (h.variation _ _ _).2, par_der h, field_dt h, field_dt h, field_dt h, ← (h.variation _ _ _).2,
      smul_sub, mul_smul_comm, smul_mul_assoc]
  · refine eq_of_field h fun f => ?_
    rw [field_dt h, field_dt h, field_dt h, field_dt h, dt_comm, smul_comm]

/-! ## Rotations -/

def IsPoly (g : SL2 → SL2 → ℂ) : Prop :=
  ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ, ∀ A B, g A B = p.eval (entries A B)

theorem IsPoly.add {f g} (a : IsPoly f) (b : IsPoly g) : IsPoly fun A B => f A B + g A B := by
  obtain ⟨p, hp⟩ := a; obtain ⟨q, hq⟩ := b
  exact ⟨p + q, fun A B => by beta_reduce; rw [map_add, hp, hq]⟩
theorem IsPoly.mul {f g} (a : IsPoly f) (b : IsPoly g) : IsPoly fun A B => f A B * g A B := by
  obtain ⟨p, hp⟩ := a; obtain ⟨q, hq⟩ := b
  exact ⟨p * q, fun A B => by beta_reduce; rw [map_mul, hp, hq]⟩
theorem IsPoly.sub {f g} (a : IsPoly f) (b : IsPoly g) : IsPoly fun A B => f A B - g A B := by
  obtain ⟨p, hp⟩ := a; obtain ⟨q, hq⟩ := b
  exact ⟨p - q, fun A B => by beta_reduce; rw [map_sub, hp, hq]⟩
theorem isPoly_rot (h : Core T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : IsPoly fun A B => ℓ (T.rot (A, B) V) :=
  h.rot_poly V ℓ
theorem isPoly_invA (i j) : IsPoly fun A _ => (A⁻¹).1 i j := by
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ⟨.X (true, 1, 1), fun A B => by simp [entries]⟩
  · exact ⟨-.X (true, 0, 1), fun A B => by simp [entries]⟩
  · exact ⟨-.X (true, 1, 0), fun A B => by simp [entries]⟩
  · exact ⟨.X (true, 0, 0), fun A B => by simp [entries]⟩
theorem isPoly_invB (i j) : IsPoly fun _ B => (B⁻¹).1 i j := by
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ⟨.X (false, 1, 1), fun A B => by simp [entries]⟩
  · exact ⟨-.X (false, 0, 1), fun A B => by simp [entries]⟩
  · exact ⟨-.X (false, 1, 0), fun A B => by simp [entries]⟩
  · exact ⟨.X (false, 0, 0), fun A B => by simp [entries]⟩

theorem ext_poly (D : Stmt.RealFormDense) {x y : SL2 → SL2 → T.L}
    (hp : ∀ ℓ : T.L →ₗ[ℂ] ℂ, IsPoly fun A B => ℓ (x A B) - ℓ (y A B))
    (e : ∀ A A' : SL2, A'.1 = A.1.map conj → x A A' = y A A') (A B) : x A B = y A B := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  obtain ⟨p, hp⟩ := hp ℓ
  beta_reduce at hp
  rw [map_sub, hp]
  exact D p (fun A A' hA => by rw [← hp, e A A' hA, sub_self]) A B

theorem ext_poly_conj (D : Stmt.RealFormDense) {x y : SL2 → SL2 → T.L}
    (hp : ∀ ℓ : T.L →ₗ[ℂ] ℂ, IsPoly fun A B => conj (ℓ (x A B)) - conj (ℓ (y A B)))
    (e : ∀ A A' : SL2, A'.1 = A.1.map conj → x A A' = y A A') (A B) : x A B = y A B := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  obtain ⟨p, hp⟩ := hp ℓ
  beta_reduce at hp
  apply (map_eq_zero (starRingEnd ℂ)).mp
  rw [map_sub, map_sub, hp]
  exact D p (fun A A' hA => by rw [← hp, e A A' hA, sub_self]) A B

theorem rotationCovariance (L : Stmt.LabelAlgebra) (D : Stmt.RealFormDense) :
    Stmt.RotationCovariance := fun T h => by
  have q (A B : SL2) (α V) :
      T.rot (A, B) (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, B) V) := by
    refine ext_poly D (x := fun A B => T.rot (A, B) (T.δ α V))
      (y := fun A B => ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, B) V)) (fun ℓ => ?_)
      (fun A A' hA => rot_δ h A A' hA α V) A B
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
    exact (isPoly_rot h _ ℓ).sub (((isPoly_invA _ _).mul (isPoly_rot h V (ℓ ∘ₗ T.δ 0))).add
      ((isPoly_invA _ _).mul (isPoly_rot h V (ℓ ∘ₗ T.δ 1))))
  have qb (A B : SL2) (α V) :
      T.rot (A, B) (T.δb α V) = ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V) := by
    refine ext_poly D (x := fun A B => T.rot (A, B) (T.δb α V))
      (y := fun A B => ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V)) (fun ℓ => ?_)
      (fun A A' hA => rot_δb h A A' hA α V) A B
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
    exact (isPoly_rot h _ ℓ).sub (((isPoly_invB _ _).mul (isPoly_rot h V (ℓ ∘ₗ T.δb 0))).add
      ((isPoly_invB _ _).mul (isPoly_rot h V (ℓ ∘ₗ T.δb 1))))
  refine fun A B V => ⟨fun α α' => ?_, fun α => q A B α V, fun α => qb A B α V⟩
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have m := (L T h).2.2.2.2.2.1
  apply smul_right_injective _ a0
  dsimp only
  rw [← map_smul, ← m, map_add, q, qb]
  simp only [qb, q, map_sum, map_smul, Finset.smul_sum]
  simp_rw [smul_comm (T.a : ℂ), ← m]
  simp only [Fin.sum_univ_two]
  module

/-! ## Adjoints -/

def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
theorem cj_apply (f : Test) (x) : cj f x = conj (f x) := rfl
theorem cj_cj (f : Test) : cj (cj f) = f := by ext x; simp [cj_apply]
theorem cj_dt (μ) (f : Test) : cj (dt μ f) = dt μ (cj f) := by
  ext x
  rw [cj_apply, dt_apply, dt_apply]
  have : (cj f : E4 → ℂ) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ f := rfl
  rw [this, ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv]
  rfl

def IsAdj (X Y : Module.End ℂ T.U.smooth) : Prop :=
  ∀ v w : T.U.smooth, ⟪(w : T.H), ((X v : T.U.smooth) : T.H)⟫_ℂ = ⟪((Y w : T.U.smooth) : T.H), (v : T.H)⟫_ℂ

theorem IsAdj.symm {X Y : Module.End ℂ T.U.smooth} (h : IsAdj X Y) : IsAdj Y X := fun v w => by
  rw [← inner_conj_symm, ← h, inner_conj_symm]
theorem IsAdj.unique {X Y Z : Module.End ℂ T.U.smooth} (h : IsAdj X Y) (k : IsAdj X Z) : Y = Z :=
  LinearMap.ext fun v => ext_inner_smooth fun u => by rw [h.symm, k.symm]
theorem IsAdj.mul {X Y Z W : Module.End ℂ T.U.smooth} (h : IsAdj X Y) (k : IsAdj Z W) :
    IsAdj (X * Z) (W * Y) := fun v w => by
  rw [Module.End.mul_apply, h, k, Module.End.mul_apply]
theorem IsAdj.sub {X Y Z W : Module.End ℂ T.U.smooth} (h : IsAdj X Y) (k : IsAdj Z W) :
    IsAdj (X - Z) (Y - W) := fun v w => by
  simp only [LinearMap.sub_apply, Submodule.coe_sub, inner_sub_left, inner_sub_right]
  rw [h, k]
theorem IsAdj.smul {X Y : Module.End ℂ T.U.smooth} (h : IsAdj X Y) (c : ℂ) :
    IsAdj (c • X) (conj c • Y) := fun v w => by
  simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left, inner_smul_right, conj_conj]
  rw [h]
theorem adj_field (h : Core T) (V) (f : Test) : IsAdj (T.field V f) (T.field (T.star V) (cj f)) :=
  h.field_star V f (cj f) fun _ => rfl
theorem adj_lo (A : SL2) : IsAdj (T := T) (lo T A) (lo T A⁻¹) := fun v w => by
  have := lo_adj (T := T) A⁻¹ v w
  rw [inv_inv] at this
  exact this.symm

theorem eq_of_cj (h : Core T) {V W : T.L} (e : ∀ f : Test, T.field V (cj f) = T.field W (cj f)) : V = W :=
  eq_of_field h fun f => by rw [← cj_cj f]; exact e _

theorem adj_Qb (h : Core T) (α) : IsAdj (T.Qb α) (-T.Q α) := fun v w => by
  rw [h.charge_star]; simp
theorem adj_Q (h : Core T) (α) : IsAdj (T.Q α) (-T.Qb α) := by
  intro v w
  have := (adj_Qb h α).symm v w
  simp only [LinearMap.neg_apply, Submodule.coe_neg, inner_neg_right, inner_neg_left] at this ⊢
  rw [← this, neg_neg]

theorem star_rot_lor (h : Core T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) :
    T.star (T.rot (A, A') V) = T.rot (A, A') (T.star V) := by
  refine eq_of_lor h A fun f => ?_
  -- adjoint of `U φ = φ' U` at `A⁻¹` side
  have e1 := lor_field h A A' hA V (cj f)
  have e2 := lor_field h A A' hA (T.star V) f
  have pc : pb A (cj f) = cj (pb A f) := by ext x; rfl
  have k : T.field (T.rot (A, A') V) (pb A (cj f)) = lo T A * T.field V (cj f) * lo T A⁻¹ := by
    rw [e1, mul_assoc, ← lo_mul, mul_inv_cancel, lo_one, mul_one]
  have a1 := adj_field h (T.rot (A, A') V) (pb A (cj f))
  rw [k, pc, cj_cj] at a1
  have a2 := ((adj_lo (T := T) A).mul (adj_field h V (cj f))).mul (adj_lo (T := T) A⁻¹)
  rw [inv_inv, cj_cj] at a2
  rw [a1.unique a2, ← e2, mul_assoc, mul_assoc, ← lo_mul, inv_mul_cancel, lo_one, mul_one]

theorem isPoly_conj {g : SL2 → SL2 → ℂ} (hg : IsPoly g) (c : SL2 → SL2)
    (hc : ∀ A, (c A).1 = A.1.map conj) : IsPoly fun A B => conj (g (c B) (c A)) := by
  obtain ⟨p, hp⟩ := hg
  refine ⟨MvPolynomial.rename (fun i => (!i.1, i.2)) (MvPolynomial.map (starRingEnd ℂ) p), fun A B => ?_⟩
  beta_reduce
  rw [hp, MvPolynomial.eval_rename, MvPolynomial.eval_map, ← MvPolynomial.eval₂_id,
    MvPolynomial.hom_eval₂]
  congr 1
  funext i
  obtain ⟨b, i, j⟩ := i
  cases b <;> simp [entries, hc]

theorem ring_swap {R : Type*} [Ring R] (q f g : R) : f * -q - -q * g = q * g - f * q := by
  rw [mul_neg, neg_mul]; abel

theorem adjointAlgebra (D : Stmt.RealFormDense) : Stmt.AdjointAlgebra := fun T h => by
  have sd (μ V) : T.star (T.der μ V) = (if μ = 0 then -1 else 1 : ℂ) • T.der μ (T.star V) := by
    refine eq_of_cj h fun f => ?_
    have a := adj_field h (T.der μ V) f
    rw [field_dt h] at a
    have b := (adj_field h V (dt μ f)).smul (if μ = 0 then -I else -1)
    rw [a.unique b, map_smul, LinearMap.smul_apply, field_dt h, cj_dt, smul_smul]
    congr 1
    split_ifs <;> simp
  have sp (V) : T.star (T.par V) = T.par (T.star V) := star_rot_lor h (-1) (-1) conj_neg_one V
  refine ⟨fun V => ?_, sd, fun α α' V => ?_, fun α V => ⟨?_, ?_⟩, ?_⟩
  · refine eq_of_field h fun f => ?_
    have a := adj_field h (T.star V) (cj f)
    rw [cj_cj] at a
    exact a.unique (adj_field h V f).symm
  · simp only [Theory.dd, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      LinearMap.map_smulₛₗ, sd]
    fin_cases α <;> fin_cases α' <;> simp [tm, pauli] <;> module
  · refine eq_of_cj h fun f => ?_
    have a := adj_field h (T.δ α V) f
    rw [← (h.variation α V f).1] at a
    have b := ((adj_Q h α).mul (adj_field h V f)).sub ((adj_field h (T.par V) f).mul (adj_Q h α))
    rw [a.unique b, ← (h.variation α _ _).2, sp, par_par]
    exact ring_swap _ _ _
  · refine eq_of_cj h fun f => ?_
    have a := adj_field h (T.δb α V) f
    rw [← (h.variation α V f).2] at a
    have b := ((adj_Qb h α).mul (adj_field h V f)).sub ((adj_field h (T.par V) f).mul (adj_Qb h α))
    rw [a.unique b, ← (h.variation α _ _).1, sp, par_par]
    exact ring_swap _ _ _
  · let c : SL2 → SL2 := fun A => ⟨A.1.map conj, by
      have := A.2
      rw [Matrix.det_fin_two] at this ⊢
      simp only [Matrix.map_apply, ← map_mul, ← map_sub, this, map_one]⟩
    have key (A B V) : T.star (T.rot (A, B) V) = T.rot (c B, c A) (T.star V) := by
      refine ext_poly_conj D (x := fun A B => T.star (T.rot (A, B) V))
        (y := fun A B => T.rot (c B, c A) (T.star V)) (fun ℓ => ?_) (fun A A' hA => ?_) A B
      · -- conj ∘ ℓ ∘ star is linear
        let m : T.L →ₗ[ℂ] ℂ :=
          { toFun := fun W => conj (ℓ (T.star W)), map_add' := by simp, map_smul' := by simp }
        have r1 : IsPoly fun A B => ℓ (T.rot (A, B) (T.star V)) := isPoly_rot h _ ℓ
        have r2 : IsPoly fun A B => m (T.rot (A, B) V) := isPoly_rot h _ m
        exact r2.sub (isPoly_conj r1 c fun _ => rfl)
      · have e1 : c A' = A := by
          apply Subtype.ext; change A'.1.map conj = A.1; rw [hA]; ext i j; simp
        have e2 : c A = A' := Subtype.ext hA.symm
        show T.star (T.rot (A, A') V) = T.rot (c A', c A) (T.star V)
        rw [e1, e2, star_rot_lor h A A' hA]
    intro A B A' B' V hA hB
    rw [key, show c A = A' from Subtype.ext hA.symm, show c B = B' from Subtype.ext hB.symm]
end GoT
