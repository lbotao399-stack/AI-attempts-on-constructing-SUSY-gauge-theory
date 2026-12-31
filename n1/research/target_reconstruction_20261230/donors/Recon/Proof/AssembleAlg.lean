import Recon.Stmt.Poincare

/-!
# Matrices for `Assemble`

Entries of `SU(2)`, the part of `SU(2)` that commutes with the boosts, the Weyl element `rr π`, and the decomposition `d (rr φ) d'` of `SU(2)`.
-/

noncomputable section

open scoped ComplexConjugate Topology

open Filter Complex Matrix GoT

namespace Recon

namespace Asm

/-- Shorthand: the matrix is unitary. -/
abbrev Un (A : SL2) : Prop := A.1 ∈ unitaryGroup (Fin 2) ℂ

theorem un_one : Un 1 := one_mem (unitaryGroup (Fin 2) ℂ)

theorem un_mul {A C : SL2} (hA : Un A) (hC : Un C) : Un (A * C) := by
  show (A * C).1 ∈ _
  rw [Matrix.SpecialLinearGroup.coe_mul]; exact mul_mem hA hC

theorem inv_eq {A : SL2} (h : Un A) : (A⁻¹).1 = A.1ᴴ := by
  have h1 : A.1ᴴ * A.1 = 1 := mem_unitaryGroup_iff'.mp h
  have h2 : A.1 * (A⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  calc (A⁻¹).1 = A.1ᴴ * A.1 * (A⁻¹).1 := by rw [h1, one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h2, mul_one]

theorem un_inv {A : SL2} (h : Un A) : Un A⁻¹ := by
  show (A⁻¹).1 ∈ _
  rw [inv_eq h]
  refine mem_unitaryGroup_iff.mpr ?_
  rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact mem_unitaryGroup_iff'.mp h

/-- A unitary matrix of determinant one is `(a, b; -b*, a*)`. -/
theorem ent {A : SL2} (h : Un A) :
    A.1 1 1 = conj (A.1 0 0) ∧ A.1 1 0 = -conj (A.1 0 1) ∧ normSq (A.1 0 0) + normSq (A.1 0 1) = 1 := by
  have e := inv_eq h
  rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two] at e
  have a := congrFun (congrFun e 0) 0
  have b := congrFun (congrFun e 1) 0
  have d := A.2
  rw [det_fin_two] at d
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, conjTranspose_apply, RCLike.star_def, cons_val_fin_one] at a b
  have b' : A.1 1 0 = -conj (A.1 0 1) := by rw [← b, neg_neg]
  refine ⟨a, b', ?_⟩
  rw [a, b', mul_conj, mul_neg, mul_conj, sub_neg_eq_add] at d
  exact_mod_cast d

theorem un_of {A : SL2} (a : A.1 1 1 = conj (A.1 0 0)) (b : A.1 1 0 = -conj (A.1 0 1)) : Un A := by
  have d := A.2
  rw [det_fin_two] at d
  refine mem_unitaryGroup_iff.mpr ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b] <;> rw [a, b] at d <;> first | linear_combination d | ring1

theorem aa_zero : aa 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aa]

theorem aa_add (s t : ℝ) : aa (s + t) = aa s * aa t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aa, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> congr 1 <;> ring

theorem aa_cont : Continuous aa := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [aa] <;> fun_prop

theorem rr_un (φ : ℝ) : Un (rr φ) := by
  refine un_of ?_ ?_ <;> simp [rr, ← Complex.ofReal_cos, ← Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]

/-- The rotation by `π` turns the boosts around. -/
theorem weyl (t : ℝ) : rr Real.pi * aa t = aa (-t) * rr Real.pi := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aa, rr, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

theorem diag_comm {A : SL2} (h : A.1 0 1 = 0) (h' : A.1 1 0 = 0) (t : ℝ) : A * aa t = aa t * A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aa, Matrix.mul_apply, Fin.sum_univ_two, h, h', mul_comm]

/-- If `m a = a n` with unitary `m`, `n` and a proper boost `a`, then `m = n` is diagonal. -/
theorem rigid {m n : SL2} (hm : Un m) (hn : Un n) {q : ℝ} (hq : 0 < q) (e : m * aa q = aa q * n) : m = n ∧ ∀ t, m * aa t = aa t * m := by
  obtain ⟨m1, m2, m3⟩ := ent hm
  obtain ⟨n1, n2, n3⟩ := ent hn
  have x := Real.exp_pos (q / 2)
  have y := Real.exp_pos (-(q / 2))
  have xy : Real.exp (-(q / 2)) < Real.exp (q / 2) := Real.exp_lt_exp.mpr (by linarith)
  have E (i j) := congrFun (congrFun (congrArg Subtype.val e) i) j
  have e00 := E 0 0
  have e01 := E 0 1
  have e10 := E 1 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, aa, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    mul_zero, zero_mul, add_zero, zero_add] at e00 e01 e10
  rw [m2, n2] at e10
  have a := congrArg norm e01
  have b := congrArg norm e10
  simp only [norm_mul, norm_neg, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos x, abs_of_pos y] at a b
  have p := norm_nonneg (m.1 0 1)
  have r := norm_nonneg (n.1 0 1)
  have m0 : m.1 0 1 = 0 := norm_eq_zero.mp (by nlinarith)
  have n0 : n.1 0 1 = 0 := norm_eq_zero.mp (by nlinarith)
  have m0' : m.1 1 0 = 0 := by rw [m2, m0]; simp
  have n0' : n.1 1 0 = 0 := by rw [n2, n0]; simp
  have d : m.1 0 0 = n.1 0 0 := mul_right_cancel₀ (ofReal_ne_zero.mpr x.ne') (e00.trans (mul_comm _ _))
  refine ⟨?_, diag_comm m0 m0'⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact d
  · exact m0.trans n0.symm
  · exact m0'.trans n0'.symm
  · show m.1 1 1 = n.1 1 1
    rw [m1, n1, d]

/-- The parameter of the boost is determined by the matrix. -/
theorem trace_kak {A u u' : SL2} (hu : Un u) (hu' : Un u') {q : ℝ} (e : A = u * aa q * u') : (A.1ᴴ * A.1).trace = (2 * Real.cosh q : ℝ) := by
  have h1 : u.1ᴴ * u.1 = 1 := mem_unitaryGroup_iff'.mp hu
  have h2 : u'.1 * u'.1ᴴ = 1 := mem_unitaryGroup_iff.mp hu'
  have : A.1ᴴ * A.1 = u'.1ᴴ * ((aa q).1ᴴ * (aa q).1 * u'.1) := by
    rw [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, conjTranspose_mul, conjTranspose_mul]
    calc _ = u'.1ᴴ * ((aa q).1ᴴ * (u.1ᴴ * u.1) * (aa q).1 * u'.1) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, mul_one]
  rw [this, trace_mul_comm, Matrix.mul_assoc, h2, mul_one, Real.cosh_eq]
  have p : Real.exp q = Real.exp (q / 2) * Real.exp (q / 2) := by rw [← Real.exp_add]; ring_nf
  have r : Real.exp (-q) = Real.exp (-(q / 2)) * Real.exp (-(q / 2)) := by rw [← Real.exp_add]; ring_nf
  rw [p, r]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, aa, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, RCLike.star_def, conj_ofReal, map_zero, mul_zero, add_zero, zero_add]
  push_cast; ring

theorem param_unique {A u u' v v' : SL2} (hu : Un u) (hu' : Un u') (hv : Un v) (hv' : Un v') {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (e : A = u * aa q * u') (f : A = v * aa r * v') : q = r := by
  have h := (trace_kak hu hu' e).symm.trans (trace_kak hv hv' f)
  have h : Real.cosh q = Real.cosh r := by
    have : 2 * Real.cosh q = 2 * Real.cosh r := by exact_mod_cast h
    linarith
  have := (abs_eq_abs.mp (le_antisymm (Real.cosh_le_cosh.mp h.le) (Real.cosh_le_cosh.mp h.ge)))
  rcases this with h | h <;> linarith

/-- The diagonal unitary matrices. -/
def dd (x : ℝ) : SL2 := ⟨!![cexp (x * I), 0; 0, cexp (-(x * I))], by rw [det_fin_two_of, ← Complex.exp_add]; simp⟩

theorem dd_un (x : ℝ) : Un (dd x) := by
  refine un_of ?_ ?_ <;> simp [dd, ← Complex.exp_conj]

theorem dd_comm (x t : ℝ) : dd x * aa t = aa t * dd x := diag_comm (by simp [dd]) (by simp [dd]) t

/-- Euler angles. -/
theorem euler {A : SL2} (h : Un A) : ∃ x φ y : ℝ, 0 ≤ φ ∧ φ ≤ Real.pi ∧ A = dd x * rr φ * dd y := by
  obtain ⟨a, b, c⟩ := ent h
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at c
  have p := norm_nonneg (A.1 0 0)
  have r := norm_nonneg (A.1 0 1)
  have c1 : ‖A.1 0 0‖ ≤ 1 := by nlinarith
  set θ := Real.arccos ‖A.1 0 0‖ with hθ
  have cs : Real.cos θ = ‖A.1 0 0‖ := Real.cos_arccos (by linarith) c1
  have sn : Real.sin θ = ‖A.1 0 1‖ := by
    rw [hθ, Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq (by nlinarith) r]; nlinarith
  have A0 : A.1 0 0 = Real.cos θ * cexp (arg (A.1 0 0) * I) := by rw [cs]; exact (norm_mul_exp_arg_mul_I _).symm
  have A1 : A.1 0 1 = -(Real.sin θ * cexp (arg (-A.1 0 1) * I)) := by rw [sn, ← norm_neg, norm_mul_exp_arg_mul_I, neg_neg]
  set α := arg (A.1 0 0)
  set β := arg (-A.1 0 1)
  have B0 : A.1 1 1 = Real.cos θ * cexp (-(α * I)) := by
    rw [a, A0, map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have B1 : A.1 1 0 = Real.sin θ * cexp (-(β * I)) := by
    rw [b, A1, map_neg, neg_neg, map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  refine ⟨(α + β) / 2, 2 * θ, (α - β) / 2, by have := Real.arccos_nonneg ‖A.1 0 0‖; positivity, ?_, ?_⟩
  · have := Real.arccos_le_pi_div_two.mpr p; linarith
  · have t : 2 * θ / 2 = θ := by ring
    have E (z w : ℂ) (k : ℂ) : cexp z * k * cexp w = k * cexp (z + w) := by rw [Complex.exp_add]; ring
    ext i j
    fin_cases i <;> fin_cases j
    · show A.1 0 0 = _
      rw [A0]; simp only [dd, rr, t, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.zero_eta, mul_zero, zero_mul, add_zero, E]
      congr 2; push_cast; ring
    · show A.1 0 1 = _
      rw [A1]; simp only [dd, rr, t, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.zero_eta, Fin.mk_one, mul_zero, zero_mul, add_zero, zero_add, E, neg_mul]
      congr 3; push_cast; ring
    · show A.1 1 0 = _
      rw [B1]; simp only [dd, rr, t, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.zero_eta, Fin.mk_one, mul_zero, zero_mul, add_zero, zero_add, E]
      congr 2; push_cast; ring
    · show A.1 1 1 = _
      rw [B0]; simp only [dd, rr, t, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, Fin.mk_one, mul_zero, zero_mul, add_zero, zero_add, E]
      congr 2; push_cast; ring

end Asm

end Recon
