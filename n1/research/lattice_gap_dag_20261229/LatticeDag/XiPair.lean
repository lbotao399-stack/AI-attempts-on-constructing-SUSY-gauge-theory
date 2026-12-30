import LatticeGap.Xi.Root
import LatticeGap.ValueSquared
import LatticeGap.Checks.Tube

/-!
# `TwoPointIsXi` holds

[OA Chiral ring relation, Theorem 2; `review/gemini2/REPORT.md` §2.4]

The two-point function `⟨φ(x) φ(y)⟩` is a constant `c₀`, and the ring relation gives `c₀ = ξ`. The theory
is the average over the vacua, so its vacuum vector need not be unique. `LatticeGap/ValueSquared.lean`
proves the same steps with `vacuum_unique` in its structure `Pre`. The part up to `vacuumValue` is copied
from there without this field; `chiral_pair` is replaced by `pair_value`, which needs no uniqueness.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.LineDeriv
open Complex Matrix Filter Topology MeasureTheory

namespace LatticeDag.Xi.Pair

open GoT Theory LatticeGap LatticeGap.Xi

/-- The hypotheses that are used. No expansion, no curl identity, no anomaly, no locality, no spectrum. -/
structure Pre (T : Theory) : Prop extends LabelRotations T, Fields T, Charges T where
  a_ne : (T.a : ℂ) ≠ 0
  φ_dim : T.φ ∈ T.dim 6
  φ_scalar : ∀ g, T.rot g T.φ = T.φ
  chiral : ∀ α, T.δb α T.φ = 0
  vacuum_lor : ∀ A, T.U.lor A T.Ω = T.Ω
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)

variable {T : Theory}

theorem field_dt (h : Pre T) (μ V) (f : Test) :
    T.field (T.der μ V) f = (if μ = 0 then -I else -1 : ℂ) • T.field V (dt μ f) :=
  h.field_der V μ f _ (dt_apply μ f)

theorem lor_field (h : Pre T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) (f : Test) :
    lo T A * T.field V f = T.field (T.rot (A, A') V) (pb A f) * lo T A := by
  ext v
  refine h.field_lor V A A' f (pb A f) hA (fun x => ?_) v
  change f (lorentz A⁻¹ (lorentz A x)) = f x
  rw [lorentz_inv]

theorem lo_Q (h : Pre T) (A : SL2) (α) : lo T A * T.Q α = ∑ β, (A⁻¹).1 α β • (T.Q β * lo T A) := by
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
  exact h.charge_lor A α v

theorem par_field (h : Pre T) (V) (f : Test) :
    lo T (-1) * T.field V f = T.field (T.par V) f * lo T (-1) := by
  ext v
  exact h.field_lor V (-1) (-1) f f conj_neg_one (fun x => by rw [lorentz_neg_one]) v

theorem ring_par {R : Type*} [Ring R] (l q f g : R) (h : l * q = -(q * l)) (e1 : l * f = g * l) (e2 : l * g = f * l) :
    l * (q * f - g * q) = -(q * g - f * q) * l := by
  have a : l * (q * f - g * q) = (l * q) * f - (l * g) * q := by noncomm_ring
  have b : -(q * g - f * q) * l = -(q * (g * l)) + f * (q * l) := by noncomm_ring
  rw [a, b, h, e2, ← e1, mul_assoc f l q, h]; noncomm_ring

theorem ring_mix {R : Type*} [Ring R] (q b f : R) (h : b * f = f * b) :
    b * (q * f - f * q) - -(q * f - f * q) * b = (q * b + b * q) * f - f * (q * b + b * q) := by
  have a : (q * b + b * q) * f - f * (q * b + b * q) = q * (b * f) + b * q * f - f * q * b - (f * b) * q := by
    noncomm_ring
  rw [a, h, ← h]
  have c : q * (b * f) = q * (f * b) := by rw [h]
  rw [c]; noncomm_ring

/-- Parity of a variation, between fields. -/
theorem par_δ (h : Pre T) (α V) (f : Test) : T.field (T.par (T.δ α V)) f = -T.field (T.δ α (T.par V)) f := by
  have q : lo T (-1) * T.Q α = -(T.Q α * lo T (-1)) := by
    rw [lo_Q h, inv_neg_one]
    fin_cases α <;> simp [Fin.sum_univ_two] <;> exact neg_one_smul ℂ (M := Module.End ℂ T.U.smooth) _
  have e1 := par_field h V f
  have e2 := par_field h (T.par V) f
  rw [par_par] at e2
  refine lo_cancel (-1) ?_
  rw [← par_field h, ← (h.variation α V f).1, ← (h.variation α _ f).1, par_par]
  exact ring_par _ _ _ _ q e1 e2

theorem adj_field (h : Pre T) (V) (f : Test) : IsAdj (T.field V f) (T.field (T.star V) (cj f)) :=
  h.field_star V f (cj f) fun _ => rfl
theorem adj_Qb (h : Pre T) (α) : IsAdj (T.Qb α) (-T.Q α) := fun v w => by
  rw [h.charge_star]; simp
theorem adj_Q (h : Pre T) (α) : IsAdj (T.Q α) (-T.Qb α) := by
  intro v w
  have := (adj_Qb h α).symm v w
  simp only [LinearMap.neg_apply, Submodule.coe_neg, inner_neg_right, inner_neg_left] at this ⊢
  rw [← this, neg_neg]

theorem move_field (h : Pre T) (V : T.L) (g : Test) (x : E4) (v : T.U.smooth) :
    T.U.move x (T.field V g v) = T.field V (g.compSubConstCLM ℂ x) (T.U.move x v) :=
  Subtype.ext (h.field_trans V x g _ (fun y => by simp) v)

/-- `[gen_e, φ_V(h)] = -φ_V(∂_e h)`. -/
theorem gen_field (h : Pre T) (e : E4) (V : T.L) (f : Test) :
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f) := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N, hN⟩ := h.field_bound (T.star V)
  obtain ⟨C, S, b⟩ := hN 0
  have dA := Deriv.hasDerivAt_tr L S (C * ‖(T.U.energy (0 + N) w : T.H)‖) (fun g => by
    have := b g w
    rw [show T.U.energy 0 = 1 from pow_zero _] at this
    rw [hL]
    refine this.trans (le_of_eq (by ring))) (Deriv.cj f) e
  have dB := Deriv.orbit_deriv v e
  have d1 := dA.inner ℂ dB
  have d2 := (hasDerivAt_const (0 : ℝ) (w : T.H)).inner ℂ (Deriv.orbit_deriv (T.field V f v) e)
  have eq : (fun r : ℝ => ⟪L (Deriv.tr (r • e) (Deriv.cj f)), T.U.trans (r • e) (v : T.H)⟫_ℂ) =
      fun r : ℝ => ⟪(w : T.H), T.U.trans (r • e) (T.field V f v : T.H)⟫_ℂ := by
    funext r
    have m := congrArg (Subtype.val) (move_field h V f (r • e) v)
    change T.U.trans (r • e) (T.field V f v : T.H) = _ at m
    rw [m, h.field_star V _ (Deriv.tr (r • e) (Deriv.cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have k := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul, Move.trans_zero]
  rw [t0, zero_smul, Deriv.tr_zero, inner_zero_left,
    add_zero, inner_neg_left, hL, hL, Deriv.ld_cj, ← h.field_star V f (Deriv.cj f) (Deriv.cj_apply f),
    ← h.field_star V _ (Deriv.cj (∂_{e} f)) (Deriv.cj_apply _)] at k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_neg, inner_sub_right, inner_neg_right]
  rw [k]
  ring

theorem fieldTranslation (h : Pre T) (ν V) (f : Test) : T.U.P ν * T.field V f - T.field V f * T.U.P ν =
    (if ν = 0 then -1 else I : ℂ) • T.field (T.der ν V) f := by
  have k := gen_field h (EuclideanSpace.single ν 1) V f
  rw [field_dt h, PoincareRep.P, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine (smul_sub _ _ _).symm.trans ?_
  rw [k, smul_neg, ← neg_smul]
  congr 1
  split_ifs <;> simp

/-- `∂_{αβ̇} φ = Q̄_β̇ (a⁻¹ Q_α φ)` between fields. -/
theorem dd_phi (h : Pre T) (α β) (f : Test) :
    T.field (T.dd α β T.φ) f = T.field (T.δb β ((T.a : ℂ)⁻¹ • T.δ α T.φ)) f := by
  have pw : T.par T.φ = T.φ := h.φ_scalar _
  have b0 : T.Qb β * T.field T.φ f = T.field T.φ f * T.Qb β := by
    have := (h.variation β T.φ f).2
    rwa [pw, h.chiral β, map_zero, LinearMap.zero_apply, sub_eq_zero] at this
  have e : T.field (T.δb β (T.δ α T.φ)) f = (T.a : ℂ) • T.field (T.dd α β T.φ) f := by
    have c : T.field (T.δb β (T.δ α T.φ)) f =
        (T.Q α * T.Qb β + T.Qb β * T.Q α) * T.field T.φ f -
          T.field T.φ f * (T.Q α * T.Qb β + T.Qb β * T.Q α) := by
      rw [← (h.variation β _ f).2, par_δ h, pw, ← (h.variation α _ f).1, pw]
      exact ring_mix _ _ _ b0
    rw [c, h.charge_mixed]
    refine (alg_mixed _ _ _ _).symm.trans ?_
    congr 1
    have t : T.field (T.dd α β T.φ) f = ∑ μ, tm μ α β • T.field (T.der μ T.φ) f := by
      simp [Theory.dd, LinearMap.sum_apply]
    rw [t]
    refine Finset.sum_congr rfl fun μ _ => ?_
    refine (congrArg (fun X => -(pauli μ α β • X)) (fieldTranslation h μ T.φ f)).trans ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    fin_cases μ <;> simp [tm, pauli] <;> ring
  rw [map_smul, map_smul, LinearMap.smul_apply, e, smul_smul, inv_mul_cancel₀ h.a_ne, one_smul]

/-- Solve the four equations `∑_ν t^ν_{αβ} p_ν = q_β A_α` for `p`. -/
theorem solve {L M : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M] (q0 q1 : L →ₗ[ℂ] M)
    (A B : L) (p0 p1 p2 p3 : M) (d00 : p0 - I • p3 = q0 A) (d01 : -(I • p1) - p2 = q1 A)
    (d10 : -(I • p1) + p2 = q0 B) (d11 : p0 + I • p3 = q1 B) :
    (∃ V W, p0 = q0 V + q1 W) ∧ (∃ V W, p1 = q0 V + q1 W) ∧ (∃ V W, p2 = q0 V + q1 W) ∧
      ∃ V W, p3 = q0 V + q1 W := by
  refine ⟨⟨(1 / 2 : ℂ) • A, (1 / 2 : ℂ) • B, ?_⟩, ⟨(I / 2) • B, (I / 2) • A, ?_⟩,
    ⟨(1 / 2 : ℂ) • B, (-1 / 2 : ℂ) • A, ?_⟩, ⟨(I / 2) • A, (-I / 2) • B, ?_⟩⟩ <;>
  simp only [map_smul, ← d00, ← d01, ← d10, ← d11] <;> match_scalars <;> ring_nf <;>
    simp only [I_sq] <;> ring_nf

theorem tm_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (p : Fin 4 → M) :
    ∑ ν, tm ν 0 0 • p ν = p 0 - I • p 3 ∧ ∑ ν, tm ν 0 1 • p ν = -(I • p 1) - p 2 ∧
      ∑ ν, tm ν 1 0 • p ν = -(I • p 1) + p 2 ∧ ∑ ν, tm ν 1 1 • p ν = p 0 + I • p 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Fin.sum_univ_four] <;> simp [tm, pauli] <;> module

/-- `∂_μ φ` is a sum of variations, between fields. -/
theorem der_phi (h : Pre T) (μ : Fin 4) :
    ∃ V W : T.L, ∀ f, T.field (T.der μ T.φ) f = T.field (T.δb 0 V + T.δb 1 W) f := by
  have d (α β : Fin 2) : ∑ ν, tm ν α β • T.field (T.der ν T.φ) = (T.field ∘ₗ T.δb β) ((T.a : ℂ)⁻¹ • T.δ α T.φ) := by
    have := LinearMap.ext (dd_phi h α β)
    rw [Theory.dd, LinearMap.sum_apply, map_sum] at this
    simpa only [LinearMap.smul_apply, LinearMap.map_smul T.field] using this
  obtain ⟨t00, t01, t10, t11⟩ := tm_sum fun ν => T.field (T.der ν T.φ)
  obtain ⟨k0, k1, k2, k3⟩ := solve _ _ _ _ _ _ _ _ (t00.symm.trans (d 0 0)) (t01.symm.trans (d 0 1))
    (t10.symm.trans (d 1 0)) (t11.symm.trans (d 1 1))
  have fin : ∃ V W, T.field (T.der μ T.φ) = (T.field ∘ₗ T.δb 0) V + (T.field ∘ₗ T.δb 1) W := by
    fin_cases μ
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  obtain ⟨V, W, e⟩ := fin
  exact ⟨V, W, fun f => by rw [e, map_add]; rfl⟩

/-- `⟨φ(f) φ_{δ̄V}(k)⟩ = 0`: the Ward identity for two fields, `δ̄φ = 0`. -/
theorem ward_zero (h : Pre T) (β : Fin 2) (V : T.L) (f k : Test) :
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field (T.δb β V) k T.Ω) : T.H)⟫_ℂ = 0 := by
  have q0 := (h.charge_vacuum β).2
  have e1 : T.field (T.δb β V) k T.Ω = T.Qb β (T.field V k T.Ω) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (h.variation β V k).2
    simpa [q0] using this.symm
  have pw : T.par T.φ = T.φ := h.φ_scalar _
  have e2 : T.field T.φ f (T.Qb β (T.field V k T.Ω)) = T.Qb β (T.field T.φ f (T.field V k T.Ω)) := by
    have := congrArg (fun A : Module.End ℂ T.U.smooth => A (T.field V k T.Ω)) (h.variation β T.φ f).2
    simp only [pw, h.chiral β, map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
      Module.End.mul_apply] at this
    exact (sub_eq_zero.mp this).symm
  rw [e1, e2, h.charge_star, (h.charge_vacuum β).1]
  simp

/-- Energy and momentum annihilate the vacuum. -/
theorem P_vac (h : Pre T) (ν) : T.U.P ν T.Ω = 0 := by
  apply Subtype.ext
  change _ • fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 _ = 0
  simp [h.vacuum_trans]

theorem field_shift (h : Pre T) (V : T.L) (g : Test) (y : E4) :
    T.U.trans y (T.field V g T.Ω) = (T.field V (g.compSubConstCLM ℂ y) T.Ω : T.H) := by
  rw [h.field_trans V y g (g.compSubConstCLM ℂ y) (fun x => by simp)]
  have : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
    Subtype.ext (h.vacuum_trans y)
  rw [this]

/-- `⟨φ(f) U(y) φ(g)⟩` does not depend on `y`, for all tests: no locality is used. -/
theorem pair_const (h : Pre T)
    (f f' g : Test) (hf : ∀ x, f' x = conj (f x)) (y : E4) :
    ⟪(T.field (T.star T.φ) f' T.Ω : T.H), T.U.trans y (T.field T.φ g T.Ω)⟫_ℂ =
      ⟪(T.field (T.star T.φ) f' T.Ω : T.H), (T.field T.φ g T.Ω : T.H)⟫_ℂ := by
  set a := (T.field (T.star T.φ) f' T.Ω : T.H)
  set u := T.field T.φ g T.Ω with hu
  have zero (ν) : ∀ y, ⟪a, T.U.trans y (T.U.P ν u : T.H)⟫_ℂ = 0 := by
    intro y
    have c := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (fieldTranslation h ν T.φ g)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, P_vac h, map_zero, sub_zero,
      LinearMap.smul_apply] at c
    obtain ⟨V, W, e⟩ := der_phi h ν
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

theorem isPoly_rot (h : Pre T) (V) (ℓ : T.L →ₗ[ℂ] ℂ) : IsPoly fun A B => ℓ (T.rot (A, B) V) :=
  h.rot_poly V ℓ

open VacuumValue (om)

theorem om_bound (h : Pre T) (V) : ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ f,
    ‖om T V f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  obtain ⟨N, hN⟩ := h.field_bound V
  obtain ⟨C, s, hC⟩ := hN 0
  refine ⟨C * ‖(T.U.energy (0 + N) T.Ω : T.H)‖, s, fun f => ?_⟩
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [h.vacuum_norm, one_mul]
  have := hC f T.Ω
  rw [PoincareRep.energy, pow_zero, Module.End.one_apply] at this
  exact this.trans (le_of_eq (by ring))

theorem om_shift (h : Pre T) (V) (y : E4) (f : Test) : om T V (f.compSubConstCLM ℂ y) = om T V f := by
  have e := h.field_trans V y f (f.compSubConstCLM ℂ y) (fun x => by simp) T.Ω
  have v : (⟨T.U.trans y (T.Ω : T.H), PoincareRep.trans_mem T.Ω.2 y⟩ : T.U.smooth) = T.Ω :=
    Subtype.ext (h.vacuum_trans y)
  rw [v] at e
  change ⟪(T.Ω : T.H), (T.field V _ T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (T.field V f T.Ω : T.H)⟫_ℂ
  rw [← e]
  conv_lhs => rw [← h.vacuum_trans y]
  exact (T.U.trans y).inner_map_map _ _

theorem om_dt (h : Pre T) (V) (μ) (f : Test) : om T V (dt μ f) = 0 := by
  obtain ⟨C, s, b⟩ := om_bound h V
  exact VacuumValue.invariant_dt _ C s b (om_shift h V) μ f

theorem om_lor (h : Pre T) (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) (f : Test) :
    om T (T.rot (A, A') V) (pb A f) = om T V f := by
  have e := congrArg (fun X : Module.End ℂ T.U.smooth => X T.Ω) (lor_field h A A' hA V f)
  have o : lo T A T.Ω = T.Ω := Subtype.ext (h.vacuum_lor A)
  simp only [Module.End.mul_apply, o] at e
  change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (T.field V f T.Ω : T.H)⟫_ℂ
  rw [← e]
  conv_lhs => rw [← h.vacuum_lor A]
  exact (T.U.lor A).inner_map_map _ _

theorem om_var (h : Pre T) (α V) (f : Test) : om T (T.δ α V) f = 0 ∧ om T (T.δb α V) f = 0 := by
  constructor
  · change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = 0
    rw [← (h.variation α V f).1]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, (h.charge_vacuum α).1, map_zero, sub_zero]
    rw [adj_Q h α]; simp [(h.charge_vacuum α).2]
  · change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = 0
    rw [← (h.variation α V f).2]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, (h.charge_vacuum α).2, map_zero, sub_zero]
    rw [adj_Qb h α]; simp [(h.charge_vacuum α).1]

theorem vacuumValue (h : Pre T) : ∃ vev : T.L →ₗ[ℂ] ℂ,
    (∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x) ∧
    (∀ μ V, vev (T.der μ V) = 0) ∧ (∀ α V, vev (T.δ α V) = 0 ∧ vev (T.δb α V) = 0) ∧
    (∀ g V, vev (T.rot g V) = vev V) ∧ ∀ V, vev (T.star V) = conj (vev V) := by
  have D := Proof.RealFormDense
  obtain ⟨e, he⟩ := exists_shrinks 0
  set k := e 0
  have one : ∫ x, k x = 1 := (he 0).2.1
  let vev : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun V => om T V k
      map_add' := fun a b => by simp [om]
      map_smul' := fun c a => by simp [om] }
  have val (V) (f : Test) : om T V f = vev V * ∫ x, f x := by
    rw [VacuumValue.eq_integral (om T V) (om_dt h V) k one f, smul_eq_mul, mul_comm]; rfl
  have lor (A A' : SL2) (hA : A'.1 = A.1.map conj) (V) : vev (T.rot (A, A') V) = vev V := by
    have := om_lor h A A' hA V k
    rw [val, WardLib.ModelLorentz.integral_pb, one, mul_one] at this
    exact this
  refine ⟨vev, val, fun μ V => ?_, fun α V => ⟨(om_var h α V k).1, (om_var h α V k).2⟩,
    fun g V => ?_, fun V => ?_⟩
  · change ⟪(T.Ω : T.H), (T.field _ _ T.Ω : T.H)⟫_ℂ = 0
    rw [field_dt h, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
    exact mul_eq_zero_of_right _ (om_dt h V μ k)
  · obtain ⟨A, B⟩ := g
    obtain ⟨p, hp⟩ := isPoly_rot h V vev
    have := D (p - .C (vev V)) (fun A A' hA => by
      rw [map_sub, ← hp, MvPolynomial.eval_C]; exact sub_eq_zero.mpr (lor A A' hA V)) A B
    rwa [map_sub, ← hp, MvPolynomial.eval_C, sub_eq_zero] at this
  · have a : om T V (cj k) = conj (om T (T.star V) k) := by
      have := adj_field h V (cj k) T.Ω T.Ω
      rw [cj_cj] at this
      exact this.trans (inner_conj_symm _ _).symm
    have i : ∫ x, cj k x = 1 := by
      simp only [cj_apply]; rw [integral_conj, one, map_one]
    rw [val, i, mul_one] at a
    rw [a]
    exact (Complex.conj_conj _).symm

/-- The chiral pair is one number times the two integrals, also if the vacuum is not unique. -/
theorem pair_value (h : Pre T) : ∃ c₀ : ℂ, ∀ f g : Test,
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ = c₀ * (∫ x, f x) * ∫ x, g x := by
  obtain ⟨e, he⟩ := exists_shrinks 0
  set k := e 0
  have one : ∫ x, k x = 1 := (he 0).2.1
  obtain ⟨N, hN⟩ := h.field_bound T.φ
  obtain ⟨C, s, hC⟩ := hN 0
  obtain ⟨N', hN'⟩ := h.field_bound (T.star T.φ)
  have hC' : ∀ f (v : T.U.smooth), ‖(T.field T.φ f v : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f * ‖(T.U.energy (0 + N) v : T.H)‖ := fun f v => by
    have := hC f v
    rwa [PoincareRep.energy, pow_zero, Module.End.one_apply] at this
  -- the second slot
  let L (f : Test) : Test →ₗ[ℂ] ℂ :=
    (innerSL ℂ (T.field (T.star T.φ) (cj f) T.Ω : T.H)).toLinearMap ∘ₗ T.U.smooth.subtype ∘ₗ
      (LinearMap.applyₗ T.Ω) ∘ₗ T.field T.φ
  have L1 (f g) : L f g = ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ :=
    (h.field_star T.φ f (cj f) (fun _ => rfl) _ _).symm
  have L2 (f g) : L f g = (∫ x, g x) * L f k := by
    refine (VacuumValue.eq_integral (L f) (fun μ g => ?_) k one g).trans (smul_eq_mul _ _)
    refine VacuumValue.invariant_dt (L f) (‖(T.field (T.star T.φ) (cj f) T.Ω : T.H)‖ *
      (C * ‖(T.U.energy (0 + N) T.Ω : T.H)‖)) s (fun g => ?_) (fun y g => ?_) μ g
    · refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      calc _ ≤ _ := mul_le_mul_of_nonneg_left (hC' g T.Ω) (norm_nonneg _)
        _ = _ := by ring
    · change ⟪_, (T.field T.φ _ T.Ω : T.H)⟫_ℂ = ⟪_, (T.field T.φ g T.Ω : T.H)⟫_ℂ
      rw [← field_shift h, pair_const h f (cj f) g fun _ => rfl]
  -- the first slot
  let M : Test →ₗ[ℂ] ℂ := (innerSL ℂ (T.Ω : T.H)).toLinearMap ∘ₗ T.U.smooth.subtype ∘ₗ
      (LinearMap.applyₗ (T.field T.φ k T.Ω)) ∘ₗ T.field T.φ
  have M1 (f) : M f = L f k := (L1 f k).symm
  have M2 (f) : M f = (∫ x, f x) * M k := by
    refine (VacuumValue.eq_integral M (fun μ g => ?_) k one f).trans (smul_eq_mul _ _)
    refine VacuumValue.invariant_dt M (C * ‖(T.U.energy (0 + N) (T.field T.φ k T.Ω) : T.H)‖) s
      (fun g => ?_) (fun y g => ?_) μ g
    · refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [h.vacuum_norm, one_mul]
      exact (hC' g _).trans (le_of_eq (by ring))
    · rw [M1, M1]
      have c : cj (g.compSubConstCLM ℂ y) = (cj g).compSubConstCLM ℂ y := by ext x; rfl
      change ⟪(T.field (T.star T.φ) (cj (g.compSubConstCLM ℂ y)) T.Ω : T.H), (T.field T.φ k T.Ω : T.H)⟫_ℂ =
        ⟪(T.field (T.star T.φ) (cj g) T.Ω : T.H), (T.field T.φ k T.Ω : T.H)⟫_ℂ
      rw [c, ← field_shift h, ← pair_const h g (cj g) k (fun _ => rfl) (-y),
        ← (T.U.trans (-y)).inner_map_map, ← T.U.trans_add]
      have t0 : ∀ u : T.H, T.U.trans 0 u = u := fun u => by
        have := T.U.trans_add 0 0 u
        rw [add_zero] at this
        exact (T.U.trans 0).injective this.symm
      rw [neg_add_cancel, t0]
  exact ⟨M k, fun f g => by rw [← L1, L2, ← M1, M2]; ring⟩

/-- The constant of the pair is the number in the ring relation. -/
theorem value_xi (h : Pre T) (S : T.ShortDistance 6 6) (ξ : ℂ) (r : LatticeGap.RingAt T S ξ) (c₀ : ℂ)
    (hv : ∀ f g : Test, ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ =
      c₀ * (∫ x, f x) * ∫ x, g x) : c₀ = ξ := by
  obtain ⟨Y, E, δ, K, δ0, -, dec, -, ⟨C₁, hC₁⟩, hE⟩ := r
  obtain ⟨vev, val, -, dl, rt, -⟩ := vacuumValue h
  obtain ⟨C₂, hC₂⟩ := hE vev
  obtain ⟨C₃, hC₃⟩ := S.remainder 1 T.φ h.φ_dim T.φ h.φ_dim
  set M := ‖(T.U.energy S.weight T.Ω : T.H)‖
  have ns : ∀ V ∈ T.nonscalar, vev V = 0 := by
    intro V hV
    refine Submodule.span_induction (p := fun V _ => vev V = 0) ?_ (map_zero _) ?_ ?_ hV
    · rintro _ ⟨g, W, rfl⟩; rw [map_sub, rt, sub_self]
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  have key : ∀ s, 0 < s → s ≤ 1 → s ≤ S.r₀ 1 →
      ‖c₀ - ξ‖ ≤ C₃ * s ^ S.δ * M * M + C₁ * s ^ δ + C₂ * s ^ δ := by
    intro s s0 s1 sr
    have vd : vev (S.D (pair s) (-pair s) T.φ T.φ) = vev (E s) := by
      have := ns _ (dec s s0)
      rw [map_sub, map_sub, (dl 0 _).2, sub_zero, sub_eq_zero] at this
      exact this
    have nm : ‖pair s‖ = s / 2 := by
      rw [pair, EuclideanSpace.norm_single, Real.norm_of_nonneg (by positivity)]
    have di : dist (pair s) (-pair s) = s := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, nm]; norm_num; ring
    have sh : (pair s, -pair s) ∈ Shape 1 (S.r₀ 1) := by
      refine ⟨fun e => ?_, by rw [di]; exact sr, ?_, ?_⟩
      · have e' : -pair s = pair s := Eq.symm e
        rw [e', dist_self] at di
        exact s0.ne di
      · change ‖pair s‖ ≤ 1 * dist (pair s) (-pair s); rw [di, nm]; linarith
      · change ‖-pair s‖ ≤ 1 * dist (pair s) (-pair s); rw [di, norm_neg, nm]; linarith
    obtain ⟨f, hf⟩ := exists_shrinks (pair s)
    obtain ⟨g, hg⟩ := exists_shrinks (-pair s)
    obtain ⟨e, he⟩ := exists_shrinks 0
    have r : ‖c₀ - S.c (pair s) (-pair s) T.φ T.φ - vev (E s)‖ ≤ C₃ * s ^ S.δ * M * M := by
      refine le_of_forall_pos_le_add fun t t0 => ?_
      obtain ⟨j, hj⟩ := (hC₃ _ _ sh (by simp [pair]) (by simp [pair]) f g e hf hg he T.Ω T.Ω t t0).exists
      rw [di] at hj
      refine le_trans (le_of_eq ?_) hj
      congr 1
      rw [Submodule.coe_sub, Submodule.coe_sub, inner_sub_right, inner_sub_right,
        hv, Submodule.coe_smul, inner_smul_right,
        inner_self_eq_norm_sq_to_K, h.vacuum_norm, val, vd, (hf j).2.1, (hg j).2.1, (he j).2.1]
      simp
    have a := hC₁ s s0 s1
    have b := (hC₂ s s0 s1).1
    calc ‖c₀ - ξ‖ = ‖(c₀ - S.c (pair s) (-pair s) T.φ T.φ - vev (E s)) +
          (S.c (pair s) (-pair s) T.φ T.φ - ξ) + vev (E s)‖ := by congr 1; ring
      _ ≤ _ := (norm_add₃_le).trans (add_le_add_three r a b)
  have pw (d : ℝ) (d0 : 0 < d) : Tendsto (fun s : ℝ => s ^ d) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 d (Or.inr d0.le)).tendsto
    rw [Real.zero_rpow d0.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun s : ℝ => C₃ * s ^ S.δ * M * M + C₁ * s ^ δ + C₂ * s ^ δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((pw _ S.δ_pos).const_mul C₃).mul_const M).mul_const M).add
      ((pw _ δ0).const_mul C₁) |>.add ((pw _ δ0).const_mul C₂)
  have : ‖c₀ - ξ‖ ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (S.r₀ 1) from lt_min one_pos (S.r₀_pos 1))]
      with s hs
    exact key s hs.1 (hs.2.trans (min_le_left _ _)) (hs.2.trans (min_le_right _ _))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem pre (l : LabelClauses T) (o : Operators T) : Pre T where
  toLabelRotations := l.rotations
  toFields := o.fields
  toCharges := o.charges
  a_ne := by exact_mod_cast l.charges.a_pos.ne'
  φ_dim := l.multiplet.φ_dim.1
  φ_scalar g := (l.multiplet.φ_scalar g).1
  chiral α := (l.multiplet.chiral α).1
  vacuum_lor := o.relativity.vacuum_lor
  field_lor := o.relativity.field_lor

/-- A constant is the continuation of the pair. -/
theorem continues_const {c₀ : ℂ} (hv : ∀ f g : Test,
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ = c₀ * (∫ x, f x) * ∫ x, g x) :
    Continues T ![T.φ, T.φ] fun _ => c₀ := by
  refine ⟨differentiableOn_const _, fun h _ => ?_⟩
  have e : ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (![T.φ, T.φ] j) (h j)).prod T.Ω : T.H)⟫_ℂ =
      ∫ x : Fin 2 → E4, c₀ * ∏ j, h j (x j) := by
    rw [integral_const_mul, integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin 2) (E := fun _ => E4)
      (fun j y => h j y), Fin.prod_univ_two, ← mul_assoc, ← hv]
    simp [List.ofFn_succ]
  rw [e]
  exact tendsto_const_nhds

/-- **The node `TwoPointIsXi`.** That the fields are centered is not used. -/
theorem twoPointIsXi : TwoPointIsXi := by
  intro T l o w hω _ S ξ r f g hfg
  have h := pre l o
  obtain ⟨c₀, hc⟩ := pair_value h
  obtain rfl := value_xi h S ξ r c₀ hc
  obtain ⟨W, hW, e⟩ := hω 1 ![T.φ, T.φ]
  have a := e ![f, g] hfg
  rw [corr_unique hW (continues_const hc) hfg, integral_const_mul,
    integral_fintype_prod_eq_prod (𝕜 := ℂ) (ι := Fin 2) (E := fun _ => E4) (fun j y => (![f, g] j) y),
    Fin.prod_univ_two, ← mul_assoc] at a
  simpa [List.ofFn_succ] using a

end LatticeDag.Xi.Pair
