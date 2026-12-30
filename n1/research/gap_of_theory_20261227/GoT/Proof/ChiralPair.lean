import GoT.Compat
import GoT.Lib.Shrink
import GoT.Stmt.VacuumMean
import GoT.Stmt.LabelAlgebra
import GoT.Stmt.FieldTranslation
import GoT.Stmt.ChiralPair

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

namespace ChiralPair

open Theory

variable {T : Theory}

/-- `⟨φ(f) φ_{δ̄V}(k)⟩ = 0`: the Ward identity for two fields, `δ̄φ = 0`. -/
theorem ward_zero (h : Core T) (β : Fin 2) (V : T.L) (f k : Test) :
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field (T.δb β V) k T.Ω) : T.H)⟫_ℂ = 0 := by
  have q0 := (h.charge_vacuum β).2
  have e1 : T.field (T.δb β V) k T.Ω = T.Qb β (T.field V k T.Ω) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (h.variation β V k).2
    simpa [q0] using this.symm
  have pw : T.par T.φ = T.φ := (h.φ_scalar _).1
  have e2 : T.field T.φ f (T.Qb β (T.field V k T.Ω)) = T.Qb β (T.field T.φ f (T.field V k T.Ω)) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A (T.field V k T.Ω)) (h.variation β T.φ f).2
    simp only [pw, (h.chiral β).1, map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
      Module.End.mul_apply] at this
    exact (sub_eq_zero.mp this).symm
  rw [e1, e2, h.charge_star, (h.charge_vacuum β).1]
  simp

theorem der_phi (LA : Stmt.LabelAlgebra) (h : Core T) (μ : Fin 4) :
    ∃ V W : T.L, T.der μ T.φ = T.δb 0 V + T.δb 1 W := by
  obtain ⟨-, -, -, -, -, mix, -, -⟩ := LA T h
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have d (α β : Fin 2) : T.dd α β T.φ = T.δb β ((T.a : ℂ)⁻¹ • T.δ α T.φ) := by
    have := mix α β T.φ
    rw [(h.chiral β).1, map_zero, zero_add] at this
    rw [map_smul, this, smul_smul, inv_mul_cancel₀ a0, one_smul]
  have d00 := d 0 0; have d01 := d 0 1; have d10 := d 1 0; have d11 := d 1 1
  simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, Fin.sum_univ_four, tm, pauli] at d00 d01 d10 d11
  norm_num at d00 d01 d10 d11
  set A := (T.a : ℂ)⁻¹ • T.δ 0 T.φ with hA
  set B := (T.a : ℂ)⁻¹ • T.δ 1 T.φ with hB
  simp only [← map_smul, ← hA, ← hB] at d00 d01 d10 d11
  fin_cases μ
  · refine ⟨(1 / 2 : ℂ) • A, (1 / 2 : ℂ) • B, ?_⟩
    simp only [map_smul, ← d00, ← d11]; simp; module
  · refine ⟨(I / 2) • B, (I / 2) • A, ?_⟩
    simp only [map_smul, ← d10, ← d01]; simp
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf
  · refine ⟨(1 / 2 : ℂ) • B, (-1 / 2 : ℂ) • A, ?_⟩
    simp only [map_smul, ← d10, ← d01]; simp
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf
  · refine ⟨(I / 2) • A, (-I / 2) • B, ?_⟩
    simp only [map_smul, ← d00, ← d11]; simp
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring_nf


/-- Energy and momentum annihilate the vacuum. -/
theorem P_vac (h : Core T) (ν) : T.U.P ν T.Ω = 0 := by
  apply Subtype.ext
  change _ • fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 _ = 0
  simp [h.vacuum_trans]

theorem field_shift (h : Core T) (V : T.L) (g : Test) (y : E4) :
    T.U.trans y (T.field V g T.Ω) = (T.field V (g.compSubConstCLM ℂ y) T.Ω : T.H) := by
  rw [h.field_trans V y g (g.compSubConstCLM ℂ y) (fun x => by simp)]
  have : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
    Subtype.ext (h.vacuum_trans y)
  rw [this]

/-- `⟨φ(f) U(y) φ(g)⟩` does not depend on `y`, for all tests: no locality is used. -/
theorem pair_const (LA : Stmt.LabelAlgebra) (FT : Stmt.FieldTranslation) (h : Core T)
    (f f' g : Test) (hf : ∀ x, f' x = conj (f x)) (y : E4) :
    ⟪(T.field (T.star T.φ) f' T.Ω : T.H), T.U.trans y (T.field T.φ g T.Ω)⟫_ℂ =
      ⟪(T.field (T.star T.φ) f' T.Ω : T.H), (T.field T.φ g T.Ω : T.H)⟫_ℂ := by
  set a := (T.field (T.star T.φ) f' T.Ω : T.H)
  set u := T.field T.φ g T.Ω with hu
  have zero (ν) : ∀ y, ⟪a, T.U.trans y (T.U.P ν u : T.H)⟫_ℂ = 0 := by
    intro y
    have c := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (FT T h ν T.φ g)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, P_vac h, map_zero, sub_zero,
      LinearMap.smul_apply] at c
    obtain ⟨V, W, e⟩ := der_phi LA h ν
    rw [hu, c, Submodule.coe_smul, map_smul, field_shift h, inner_smul_right,
      ← h.field_star T.φ f f' hf, e, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      Submodule.coe_add, inner_add_right, ward_zero h, ward_zero h]
    simp
  have sm : ContDiff ℝ ∞ fun x => T.U.trans x (u : T.H) := u.2
  have df : Differentiable ℝ fun x => T.U.trans x (u : T.H) := sm.differentiable (by simp)
  let I0 : T.H →L[ℝ] ℂ := (innerSL ℂ a).restrictScalars ℝ
  have hd (x) : HasFDerivAt (fun x => I0 (T.U.trans x (u : T.H)))
      (I0.comp (fderiv ℝ (fun x => T.U.trans x (u : T.H)) x)) x :=
    I0.hasFDerivAt.comp x (df x).hasFDerivAt
  have k : ∀ x, fderiv ℝ (fun x => I0 (T.U.trans x (u : T.H))) x = 0 := by
    intro x
    rw [(hd x).fderiv]
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun ν => ?_)
    have mv : fderiv ℝ (fun x => T.U.trans x (u : T.H)) x (EuclideanSpace.single ν 1) =
        T.U.trans x (fderiv ℝ (fun x => T.U.trans x (u : T.H)) 0 (EuclideanSpace.single ν 1)) := by
      have L := (((T.U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
        ℝ).hasFDerivAt).comp (0 : E4) (df 0).hasFDerivAt
      have R : HasFDerivAt (fun z => T.U.trans (x + z) (u : T.H))
          (fderiv ℝ (fun x => T.U.trans x (u : T.H)) x) (0 : E4) := by
        have s : HasFDerivAt (fun z : E4 => x + z) (ContinuousLinearMap.id ℝ E4) 0 :=
          (hasFDerivAt_id (0 : E4)).const_add x
        have d : HasFDerivAt (fun x => T.U.trans x (u : T.H))
          (fderiv ℝ (fun x => T.U.trans x (u : T.H)) x) (x + 0) := by
          simpa using (df x).hasFDerivAt
        exact HasFDerivAt.comp (0 : E4) (g := fun x => T.U.trans x (u : T.H)) d s
      rw [show (fun z => T.U.trans (x + z) (u : T.H)) = fun z => T.U.trans x (T.U.trans z u) from
        funext fun z => T.U.trans_add x z u] at R
      exact congrArg (fun A : E4 →L[ℝ] T.H => A (EuclideanSpace.single ν 1)) (R.unique L)
    have z0 := zero ν x
    change ⟪a, T.U.trans x ((if ν = 0 then -I else I) •
      fderiv ℝ (fun x => T.U.trans x (u : T.H)) 0 (EuclideanSpace.single ν 1))⟫_ℂ = 0 at z0
    rw [map_smul, inner_smul_right] at z0
    have : (if ν = 0 then -I else I) ≠ 0 := by split <;> simp
    have z1 := (mul_eq_zero.mp z0).resolve_left this
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change ⟪a, fderiv ℝ (fun x => T.U.trans x (u : T.H)) x (EuclideanSpace.single ν 1)⟫_ℂ = 0
    rw [mv, z1]
  have := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (hd x).differentiableAt) k y 0
  have t0 : T.U.trans 0 (u : T.H) = u := by
    have := T.U.trans_add 0 0 (u : T.H)
    rw [add_zero] at this
    exact (T.U.trans 0).injective this.symm
  change ⟪a, T.U.trans y (u : T.H)⟫_ℂ = ⟪a, T.U.trans 0 (u : T.H)⟫_ℂ at this
  rwa [t0] at this

/-- S5: the chiral pair is constant and factorizes, for all tests. -/
theorem chiral_pair (LA : Stmt.LabelAlgebra) (FT : Stmt.FieldTranslation) (VM : Stmt.VacuumMean)
    (h : Core T) (v : ℂ)
    (hv : ∀ h : Test, ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x) (f g : Test) :
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ =
      v ^ 2 * (∫ x, f x) * ∫ x, g x := by
  let f' : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
  have hf : ∀ x, f' x = conj (f x) := fun x => rfl
  obtain ⟨e, he⟩ := exists_shrinks 0
  have one := (he 0).2.1
  have lim := VM T h (e 0) one (T.field T.φ g T.Ω)
  set a := (T.field (T.star T.φ) f' T.Ω : T.H)
  have k (R : ℝ) : ⟪a, ∫ x, e 0 x • T.U.trans (R • x) (T.field T.φ g T.Ω)⟫_ℂ =
      ⟪a, (T.field T.φ g T.Ω : T.H)⟫_ℂ := by
    have i : MeasureTheory.Integrable
        (fun x => e 0 x • T.U.trans (R • x) (T.field T.φ g T.Ω : T.H)) :=
      ((e 0).integrable (μ := MeasureTheory.volume)).smul_bdd ‖(T.field T.φ g T.Ω : T.H)‖
        ((T.U.trans_continuous _).comp (continuous_const_smul R)).aestronglyMeasurable
        (Eventually.of_forall fun x => by simp)
    rw [← integral_inner i]
    simp only [inner_smul_right, a, pair_const LA FT h f f' g hf]
    rw [MeasureTheory.integral_mul_const, one, one_mul]
  have l2 := (tendsto_const_nhds (x := a)).inner (𝕜 := ℂ) lim
  simp only [k] at l2
  have := tendsto_nhds_unique l2 tendsto_const_nhds
  rw [h.field_star T.φ f f' hf, ← this, inner_smul_right, hv,
    ← h.field_star T.φ f f' hf, hv]
  ring

end ChiralPair

theorem Proof.ChiralPair (LA : Stmt.LabelAlgebra) (FT : Stmt.FieldTranslation) (VM : Stmt.VacuumMean) :
    Stmt.ChiralPair := fun _ h v hv f g => ChiralPair.chiral_pair LA FT VM h v hv f g

end GoT
