import GapFromTarget.Lists
import LatticeDag.Recover
import LatticeDag.Mirror

/-!
# Labels, charges and rotations from the lists

These are the proofs of `gap_of_theory_20261227/GoT/Lib/Labels.lean`. There every lemma assumes `SYM T`, which is the conclusion here, so they
cannot be imported; they are repeated with `SYM T` replaced by `Kin T`, the clauses of the first two lists.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Action LatticeDag.Charges

namespace GapFromTarget

structure Kin (T : Theory) : Prop extends Target T, Steps T

theorem Kin.fields {T : Theory} (h : Kin T) : Fields T := NormFields.fields { h with }

variable {T : Theory}

theorem eq_of_field (h : Kin T) {V W : T.L} (e : ∀ f : Test, T.field V f = T.field W f) : V = W := by
  rw [← sub_eq_zero]
  exact h.field_injective _ fun f _ => by rw [map_sub, LinearMap.sub_apply, e, sub_self]

theorem field_dt (h : Kin T) (μ V) (f : Test) :
    T.field (T.der μ V) f = (if μ = 0 then -I else -1 : ℂ) • T.field V (dt μ f) :=
  h.field_der V μ f _ (dt_apply μ f)

theorem lor_field (h : Kin T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) (f : Test) :
    lo T A * T.field V f = T.field (T.rot (A, A') V) (pb A f) * lo T A := by
  ext v
  refine h.field_lor V A A' f (pb A f) hA (fun x => ?_) v
  change f (lorentz A⁻¹ (lorentz A x)) = f x
  rw [lorentz_inv]

theorem eq_of_lor (h : Kin T) (A : SL2) {V W : T.L}
    (e : ∀ f : Test, T.field V (pb A f) * lo T A = T.field W (pb A f) * lo T A) : V = W :=
  eq_of_field h fun f => by rw [← pb_surj A f]; exact lo_cancel A (e _)

theorem lo_Q (h : Kin T) (A : SL2) (α) : lo T A * T.Q α = ∑ β, (A⁻¹).1 α β • (T.Q β * lo T A) := by
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
  exact h.charge_lor A α v

theorem lo_Qb (h : Kin T) (A : SL2) (α) :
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

theorem rot_δ (h : Kin T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (α V) :
    T.rot (A, A') (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, A') V) := by
  refine eq_of_lor h A fun f => ?_
  rw [← lor_field h A A' hA, ← (h.variation α V f).1, mul_sub, ← mul_assoc, ← mul_assoc, lo_Q h,
    lor_field h A A' hA, mul_assoc _ (lo T A), lo_Q h, ← par_rot]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← (h.variation _ _ _).1,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub,
    Finset.sum_sub_distrib, mul_assoc, lor_field h A A' hA]

theorem rot_δb (h : Kin T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (α V) :
    T.rot (A, A') (T.δb α V) = ∑ β, (A'⁻¹).1 α β • T.δb β (T.rot (A, A') V) := by
  simp only [inv_map_conj A A' hA]
  refine eq_of_lor h A fun f => ?_
  rw [← lor_field h A A' hA, ← (h.variation α V f).2, mul_sub, ← mul_assoc, ← mul_assoc, lo_Qb h,
    lor_field h A A' hA, mul_assoc _ (lo T A), lo_Qb h, ← par_rot]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← (h.variation _ _ _).2,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub,
    Finset.sum_sub_distrib, mul_assoc, lor_field h A A' hA]

theorem par_δ (h : Kin T) (α V) : T.par (T.δ α V) = -T.δ α (T.par V) := by
  have := rot_δ h (-1) (-1) conj_neg_one α V
  rw [inv_neg_one] at this
  fin_cases α <;> simpa [Fin.sum_univ_two, Theory.par] using this

theorem par_δb (h : Kin T) (α V) : T.par (T.δb α V) = -T.δb α (T.par V) := by
  have := rot_δb h (-1) (-1) conj_neg_one α V
  rw [inv_neg_one] at this
  fin_cases α <;> simpa [Fin.sum_univ_two, Theory.par] using this

theorem par_field (h : Kin T) (V) (f : Test) :
    lo T (-1) * T.field V f = T.field (T.par V) f * lo T (-1) := by
  ext v
  exact h.field_lor V (-1) (-1) f f conj_neg_one (fun x => by rw [lorentz_neg_one]) v

theorem par_der (h : Kin T) (μ V) : T.par (T.der μ V) = T.der μ (T.par V) :=
  eq_of_field h fun f => lo_cancel (-1) (by
    rw [← par_field h, field_dt h, field_dt h, mul_smul_comm, par_field h, smul_mul_assoc])

theorem two_δδ (h : Kin T) (α β V) (f : Test) : T.field (T.δ α (T.δ β V)) f =
    T.Q α * (T.Q β * T.field V f - T.field (T.par V) f * T.Q β) -
      (-(T.Q β * T.field (T.par V) f - T.field V f * T.Q β)) * T.Q α := by
  rw [← (h.variation α _ f).1, par_δ h, map_neg, ← (h.variation β V f).1]
  congr 2
  change -(T.field (T.δ β (T.par V)) f) = _
  rw [← (h.variation β _ f).1, par_par]

theorem two_bb (h : Kin T) (α β V) (f : Test) : T.field (T.δb α (T.δb β V)) f =
    T.Qb α * (T.Qb β * T.field V f - T.field (T.par V) f * T.Qb β) -
      (-(T.Qb β * T.field (T.par V) f - T.field V f * T.Qb β)) * T.Qb α := by
  rw [← (h.variation α _ f).2, par_δb h, map_neg, ← (h.variation β V f).2]
  congr 2
  change -(T.field (T.δb β (T.par V)) f) = _
  rw [← (h.variation β _ f).2, par_par]

theorem two_δb (h : Kin T) (α β V) (f : Test) : T.field (T.δ α (T.δb β V)) f =
    T.Q α * (T.Qb β * T.field V f - T.field (T.par V) f * T.Qb β) -
      (-(T.Qb β * T.field (T.par V) f - T.field V f * T.Qb β)) * T.Q α := by
  rw [← (h.variation α _ f).1, par_δb h, map_neg, ← (h.variation β V f).2]
  congr 2
  change -(T.field (T.δb β (T.par V)) f) = _
  rw [← (h.variation β _ f).2, par_par]

theorem two_bδ (h : Kin T) (α β V) (f : Test) : T.field (T.δb α (T.δ β V)) f =
    T.Qb α * (T.Q β * T.field V f - T.field (T.par V) f * T.Q β) -
      (-(T.Q β * T.field (T.par V) f - T.field V f * T.Q β)) * T.Qb α := by
  rw [← (h.variation α _ f).2, par_δ h, map_neg, ← (h.variation β V f).1]
  congr 2
  change -(T.field (T.δ β (T.par V)) f) = _
  rw [← (h.variation β _ f).1, par_par]

theorem Qb_anti (h : Kin T) (α β) : T.Qb α * T.Qb β + T.Qb β * T.Qb α = 0 := by
  refine LinearMap.ext fun v => ext_inner_smooth fun u => ?_
  have := congrArg (fun X : Module.End ℂ T.U.smooth => ⟪((X u : T.U.smooth) : T.H), (v : T.H)⟫_ℂ)
    (h.charge_anti α β)
  simp only [LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, inner_add_left,
    inner_add_right, h.charge_star, neg_neg, LinearMap.zero_apply, Submodule.coe_zero,
    inner_zero_left, inner_zero_right] at this ⊢
  rw [add_comm]; exact this

theorem labelAlgebra (h : Kin T) :
  (∀ V, T.par (T.par V) = V) ∧
  (∀ α V, T.par (T.δ α V) = -T.δ α (T.par V) ∧ T.par (T.δb α V) = -T.δb α (T.par V)) ∧
  (∀ μ V, T.par (T.der μ V) = T.der μ (T.par V)) ∧
  (∀ α β V, T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0) ∧
  (∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0) ∧
  (∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V) ∧
  (∀ α μ V, T.δ α (T.der μ V) = T.der μ (T.δ α V) ∧
    T.δb α (T.der μ V) = T.der μ (T.δb α V)) ∧
  ∀ μ ν V, T.der μ (T.der ν V) = T.der ν (T.der μ V) := by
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
    have q := sub_eq_iff_eq_add'.mpr (P_field h.fields μ V f)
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

theorem isPoly_rot (h : Kin T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : IsPoly fun A B => ℓ (T.rot (A, B) V) :=
  h.rot_poly V ℓ

theorem rotationCovariance (h : Kin T) (D : Stmt.RealFormDense) :
  ∀ (A B : SL2) V,
  (∀ α α', T.rot (A, B) (T.dd α α' V) =
    ∑ β, ∑ β', ((A⁻¹).1 α β * (B⁻¹).1 α' β') • T.dd β β' (T.rot (A, B) V)) ∧
  (∀ α, T.rot (A, B) (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, B) V)) ∧
  ∀ α, T.rot (A, B) (T.δb α V) = ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V) := by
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
  have m := (labelAlgebra h).2.2.2.2.2.1
  apply smul_right_injective _ a0
  dsimp only
  rw [← map_smul, ← m, map_add, q, qb]
  simp only [qb, q, map_sum, map_smul, Finset.smul_sum]
  simp_rw [smul_comm (T.a : ℂ), ← m]
  simp only [Fin.sum_univ_two]
  module

theorem adj_field (h : Kin T) (V) (f : Test) : IsAdj (T.field V f) (T.field (T.star V) (cj f)) :=
  h.field_star V f (cj f) fun _ => rfl

theorem eq_of_cj (h : Kin T) {V W : T.L} (e : ∀ f : Test, T.field V (cj f) = T.field W (cj f)) : V = W :=
  eq_of_field h fun f => by rw [← cj_cj f]; exact e _

theorem adj_Qb (h : Kin T) (α) : IsAdj (T.Qb α) (-T.Q α) := fun v w => by
  rw [h.charge_star]; simp

theorem adj_Q (h : Kin T) (α) : IsAdj (T.Q α) (-T.Qb α) := by
  intro v w
  have := (adj_Qb h α).symm v w
  simp only [LinearMap.neg_apply, Submodule.coe_neg, inner_neg_right, inner_neg_left] at this ⊢
  rw [← this, neg_neg]

theorem star_rot_lor (h : Kin T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) :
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
  have a2 := ((GoT.adj_lo (T := T) A).mul (adj_field h V (cj f))).mul (GoT.adj_lo (T := T) A⁻¹)
  rw [inv_inv, cj_cj] at a2
  rw [a1.unique a2, ← e2, mul_assoc, mul_assoc, ← lo_mul, inv_mul_cancel, lo_one, mul_one]

theorem adjointAlgebra (h : Kin T) (D : Stmt.RealFormDense) :
  (∀ V, T.star (T.star V) = V) ∧
  (∀ μ V, T.star (T.der μ V) = (if μ = 0 then -1 else 1 : ℂ) • T.der μ (T.star V)) ∧
  (∀ α α' V, T.star (T.dd α α' V) = -T.dd α' α (T.star V)) ∧
  (∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V)) ∧
    T.star (T.δb α V) = T.δ α (T.star (T.par V))) ∧
  ∀ (A B A' B' : SL2) V, A'.1 = A.1.map conj → B'.1 = B.1.map conj →
    T.star (T.rot (A, B) V) = T.rot (B', A') (T.star V) := by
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

end GapFromTarget
