import LatticeDag.Ring
import LatticeDag.Charges
import GoT.Proof.StaticField

/-!
# `⟨φ(x) φ(y)⟩` is constant in every mixture of vacua

`PairConstant` was a leaf. It follows from the leaves about the charges: every derivative of `φ` is a sum of two terms `Q̄ V`, and
`Q̄` kills the vacuum and commutes with `φ`. So all derivatives of `⟨φ(f) φ(g)⟩` vanish.
The proof was found by the adversarial review of the leaves (Gemini, 2026-12-29).
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open Filter Complex Matrix MeasureTheory GoT GoT.Theory LatticeGap

namespace LatticeDag.PairConstant

variable {T : Theory}

theorem ward_left (ca : Charges.ChargeActionT T) (cl : Charges.ChiralLabelsT T)
    (β : Fin 2) (V : T.L) (f k : Test) :
    ⟪(T.Ω : T.H), (T.field (T.δb β V) f (T.field T.φ k T.Ω) : T.H)⟫_ℂ = 0 := by
  have pw : T.par T.φ = T.φ := (cl.φ_scalar _).1
  have qφ : T.Qb β (T.field T.φ k T.Ω) = 0 := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (ca.variation β T.φ k).2
    simpa [pw, (cl.chiral β).1, (ca.vacuum β).2] using this
  have hv := congrArg (fun A : Module.End ℂ T.U.smooth => A (T.field T.φ k T.Ω)) (ca.variation β V f).2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, qφ, map_zero, sub_zero] at hv
  rw [← hv, ca.star, (ca.vacuum β).1]
  simp

theorem ward_right (ca : Charges.ChargeActionT T) (cl : Charges.ChiralLabelsT T)
    (β : Fin 2) (V : T.L) (f k : Test) :
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field (T.δb β V) k T.Ω) : T.H)⟫_ℂ = 0 := by
  have q0 := (ca.vacuum β).2
  have e1 : T.field (T.δb β V) k T.Ω = T.Qb β (T.field V k T.Ω) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (ca.variation β V k).2
    simpa [q0] using this.symm
  have pw : T.par T.φ = T.φ := (cl.φ_scalar _).1
  have e2 : T.field T.φ f (T.Qb β (T.field V k T.Ω)) = T.Qb β (T.field T.φ f (T.field V k T.Ω)) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A (T.field V k T.Ω)) (ca.variation β T.φ f).2
    simp only [pw, (cl.chiral β).1, map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
      Module.End.mul_apply] at this
    exact (sub_eq_zero.mp this).symm
  rw [e1, e2, ca.star, (ca.vacuum β).1]
  simp

theorem der_phi_label (la : Charges.LabelAlgebraT T) (cl : Charges.ChiralLabelsT T)
    (a0 : (T.a : ℂ) ≠ 0) (μ : Fin 4) :
    ∃ V W : T.L, T.der μ T.φ = T.δb 0 V + T.δb 1 W := by
  have d (α β : Fin 2) : ∑ ν, tm ν α β • T.der ν T.φ = T.δb β ((T.a : ℂ)⁻¹ • T.δ α T.φ) := by
    have m := la.mixed α β T.φ
    rw [(cl.chiral β).1, map_zero, zero_add] at m
    rw [map_smul, m, smul_smul, inv_mul_cancel₀ a0, one_smul]
    rfl
  obtain ⟨t00, t01, t10, t11⟩ := GoT.VS.tm_sum fun ν => T.der ν T.φ
  obtain ⟨k0, k1, k2, k3⟩ := GoT.VS.solve (T.δb 0) (T.δb 1) _ _ _ _ _ _
    (t00.symm.trans (d 0 0)) (t01.symm.trans (d 0 1))
    (t10.symm.trans (d 1 0)) (t11.symm.trans (d 1 1))
  fin_cases μ
  · exact k0
  · exact k1
  · exact k2
  · exact k3

theorem twoPoint_of_mixture (hf : Fields T) (sc : LabelCharges T)
    (la : Charges.LabelAlgebraT T) (ca : Charges.ChargeActionT T)
    (cl : Charges.ChiralLabelsT T) : ∃ ξ : ℂ, Ring.TwoPoint T ξ := by
  have a0 : (T.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sc.a_pos.ne'
  obtain ⟨e, he⟩ := GoT.exists_shrinks 0
  set h0 : Test := e 0
  have one : ∫ x, h0 x = 1 := (he 0).2.1
  let B : Test →ₗ[ℂ] Test →ₗ[ℂ] ℂ :=
    { toFun := fun f =>
        { toFun := fun g => ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ
          map_add' := fun g₁ g₂ => by simp [inner_add_right]
          map_smul' := fun c g => by simp [inner_smul_right] }
      map_add' := fun f₁ f₂ => by ext g; simp [inner_add_right]
      map_smul' := fun c f => by ext g; simp [inner_smul_right] }
  have u_ne (μ : Fin 4) : (if μ = 0 then -I else -1 : ℂ) ≠ 0 := by split_ifs <;> simp
  have kill_r (f : Test) (μ : Fin 4) (g : Test) : B f (GoT.dt μ g) = 0 := by
    obtain ⟨V, W, hVW⟩ := der_phi_label la cl a0 μ
    have fd := hf.field_der T.φ μ g (GoT.dt μ g) (GoT.dt_apply μ g)
    have : T.field T.φ (GoT.dt μ g) = (if μ = 0 then -I else -1 : ℂ)⁻¹ • T.field (T.der μ T.φ) g := by
      rw [fd, inv_smul_smul₀ (u_ne μ)]
    change ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ (GoT.dt μ g) T.Ω) : T.H)⟫_ℂ = 0
    have step : T.field T.φ f (T.field T.φ (GoT.dt μ g) T.Ω) =
        (if μ = 0 then -I else -1 : ℂ)⁻¹ •
          (T.field T.φ f (T.field (T.δb 0 V) g T.Ω) + T.field T.φ f (T.field (T.δb 1 W) g T.Ω)) := by
      rw [this, hVW]
      simp [LinearMap.add_apply, map_add, map_smul]
    rw [step, Submodule.coe_smul, Submodule.coe_add, inner_smul_right, inner_add_right,
      ward_right ca cl, ward_right ca cl]
    simp
  have kill_l (μ : Fin 4) (f : Test) : (B.flip h0) (GoT.dt μ f) = 0 := by
    obtain ⟨V, W, hVW⟩ := der_phi_label la cl a0 μ
    have fd := hf.field_der T.φ μ f (GoT.dt μ f) (GoT.dt_apply μ f)
    have : T.field T.φ (GoT.dt μ f) = (if μ = 0 then -I else -1 : ℂ)⁻¹ • T.field (T.der μ T.φ) f := by
      rw [fd, inv_smul_smul₀ (u_ne μ)]
    change ⟪(T.Ω : T.H), (T.field T.φ (GoT.dt μ f) (T.field T.φ h0 T.Ω) : T.H)⟫_ℂ = 0
    have step : T.field T.φ (GoT.dt μ f) (T.field T.φ h0 T.Ω) =
        (if μ = 0 then -I else -1 : ℂ)⁻¹ •
          (T.field (T.δb 0 V) f (T.field T.φ h0 T.Ω) + T.field (T.δb 1 W) f (T.field T.φ h0 T.Ω)) := by
      rw [this, hVW]
      simp [LinearMap.add_apply, LinearMap.smul_apply]
    rw [step, Submodule.coe_smul, Submodule.coe_add, inner_smul_right, inner_add_right,
      ward_left ca cl, ward_left ca cl]
    simp
  set ξ : ℂ := B h0 h0
  have eq_all (f g : Test) : B f g = ξ * (∫ x, f x) * (∫ x, g x) := by
    have r1 := GoT.StaticField.eq_integral (B f) (kill_r f) h0 one g
    have r2 := GoT.StaticField.eq_integral (B.flip h0) kill_l h0 one f
    change B f g = (∫ x, g x) * B f h0 at r1
    change B f h0 = (∫ x, f x) * ξ at r2
    rw [r1, r2]; ring
  refine ⟨ξ, fun _ => ξ, ⟨differentiableOn_const ξ, fun h _ => ?_⟩, fun _ _ _ => rfl⟩
  have int_eq : (∫ x : Fin 2 → E4, ξ * ∏ j : Fin 2, h j (x j)) =
      ⟪(T.Ω : T.H), ((List.ofFn fun j : Fin 2 => T.field (![T.φ, T.φ] j) (h j)).prod T.Ω : T.H)⟫_ℂ := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Module.End.mul_apply]
    change (∫ x : Fin 2 → E4, ξ * ∏ j : Fin 2, h j (x j)) = B (h 0) (h 1)
    rw [eq_all (h 0) (h 1), MeasureTheory.integral_const_mul]
    have prod_int : (∫ x : Fin 2 → E4, ∏ j : Fin 2, h j (x j)) = (∫ x, h 0 x) * (∫ y, h 1 y) := by
      rw [MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin 2) (E := fun _ => E4)
        (fun j y => h j y)]
      simp [Fin.prod_univ_two]
    rw [prod_int]; ring
  rw [← int_eq]
  exact tendsto_const_nhds

theorem pairConstant_of_leaves (P : Programme) (fo : P.FieldOperators) (sc : Charges.ChargeScale P)
    (la : Charges.LabelAlgebra P) (ca : Charges.ChargeAction P) (cl : Charges.ChiralLabels P) :
    Ring.PairConstant P :=
  fun s e => twoPoint_of_mixture (fo s).2 (sc s e) (la s e) (ca s e) (cl s e)

end LatticeDag.PairConstant

#print axioms LatticeDag.PairConstant.pairConstant_of_leaves
