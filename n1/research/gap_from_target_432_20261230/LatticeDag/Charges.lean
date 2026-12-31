import GoT.Lib.Energy
import LatticeGap.Sectors
import Plateau
import SpinConservation

/-!
# Charges, current multiplet, anomaly, stress tensor

The nodes `Supercharges`, `CurrentMultiplet`, `AnomalyNonzero` and `StressTranslates` from leaves. Every leaf
speaks about the limit theories `(P.limit s).T` of the programme. Proved here is only algebra: which clauses of
the nodes follow from which.

`OA` is `n1/research/overlap_adjoint_20261205`. Its notes are conditional on their cited inputs and on gluino mass
zero (`m = 0`), as for the other nodes. "Older functional": the notes of December 25 use another schedule than the
limits here. [OA Schedule older fields, Theorem 2 (10), Corollaries 2 and 3] and [OA Schedule symmetry §1] carry
the current multiplet over.

`Plateau`, `Components`, `StressClaim` and `OneClaim` are modules of `overlap_stress_translation_20261230` (#1725,
merged). `ChargeConservation` and `BalanceData` are modules of `overlap_current_conservation_20261230` (#1737, merged).
`SpinDerive` and `SpinConservation` are modules of `overlap_spinor_trace_recovery_20261230` (#1743, merged). They give both traces and the
symmetry of `Θ`, and the conservation of `J`, `J̄` and `Θ`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology LineDeriv

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap

namespace LatticeDag.Charges

variable {T : Theory}

/-! ## What the leaves say about one theory -/

/-- The charges and derivatives on labels obey the supersymmetry algebra. -/
structure LabelAlgebraT (T : Theory) : Prop where
  anti : ∀ α β V, T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0
  antib : ∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0
  mixed : ∀ α α' V, T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V
  der_der : ∀ μ ν V, T.der μ (T.der ν V) = T.der ν (T.der μ V)
  δb_der : ∀ α μ V, T.δb α (T.der μ V) = T.der μ (T.δb α V)

/-- The charges on labels are spinors. -/
structure ChargeSpinT (T : Theory) : Prop where
  spin : ∀ (A B : SL2) α V, T.rot (A, B) (T.δ α V) = ∑ β, (A⁻¹).1 α β • T.δ β (T.rot (A, B) V)
  spinb : ∀ (A B : SL2) α V, T.rot (A, B) (T.δb α V) = ∑ β, (B⁻¹).1 α β • T.δb β (T.rot (A, B) V)

/-- The scalars `φ, φ̄` and the axial current `R`: dimension three, spin, chirality. -/
structure ChiralLabelsT (T : Theory) : Prop where
  φ_dim : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  φ_scalar : ∀ g, T.rot g T.φ = T.φ ∧ T.rot g T.φb = T.φb
  R_vector : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) =
    ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β'
  chiral : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0

/-- The variations of `R`, `J`, `J̄` and the gamma traces of the currents. -/
structure CurrentVariationsT (T : Theory) : Prop where
  δR : ∀ α β β', T.δ α (T.bi T.R β β') =
    T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  δbR : ∀ α β β', T.δb α (T.bi T.R β β') =
    -T.bi (fun μ => T.Jb μ α) β β' + (4 * T.rb / 3 * epsd α β') • T.lam β
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' =
    (2 * T.r * eps α β) • T.lamb β'
  Jb_trace : ∀ α β β', T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α =
    (2 * T.rb * epsd α β') • T.lam β
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  δJb : ∀ α μ α', T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

/-- The adjoint on the multiplet. -/
structure ReflectionT (T : Theory) : Prop where
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb
  J_star : ∃ c : ℂ, ∀ α β γ,
    T.star (T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ) =
      c • (T.bi (fun μ => T.J μ γ) α β + T.bi (fun μ => T.J μ α) γ β)
  Θ_star : ∀ μ ν, T.star (T.Θ μ ν) = (if μ = 0 ↔ ν = 0 then 1 else -1 : ℂ) • T.Θ μ ν


/-! ## Dimensions of the labels -/

theorem mem_of_components (S : Submodule ℂ T.L) {X : Fin 4 → T.L} (h : ∀ a b, ∑ μ, tm μ a b • X μ ∈ S) :
    ∀ μ, X μ ∈ S := fun μ => (Submodule.Quotient.mk_eq_zero S).mp <|
  LocalStress.components (X := fun μ => S.mkQ (X μ)) (fun a b => by
    have := (Submodule.Quotient.mk_eq_zero S).mpr (h a b)
    rw [← Submodule.mkQ_apply, map_sum] at this
    simpa only [map_smul] using this) μ

theorem bi_mem (S : Submodule ℂ T.L) {X : Fin 4 → T.L} (h : ∀ μ, X μ ∈ S) (a b) : T.bi X a b ∈ S :=
  S.sum_mem fun μ _ => S.smul_mem _ (h μ)

theorem J_dim (δd : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1))
    (φd : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6) (Rd : ∀ μ, T.R μ ∈ T.dim 6)
    (δR : ∀ α β β', T.δ α (T.bi T.R β β') =
      T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β')
    (δbR : ∀ α β β', T.δb α (T.bi T.R β β') =
      -T.bi (fun μ => T.Jb μ α) β β' + (4 * T.rb / 3 * epsd α β') • T.lam β) :
    ∀ μ α, T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7 := by
  intro μ α
  constructor
  · refine mem_of_components (X := fun μ => T.J μ α) _ (fun β β' => ?_) μ
    change T.bi (fun μ => T.J μ α) β β' ∈ _
    rw [← sub_add_cancel (T.bi (fun μ => T.J μ α) β β') ((4 * T.r / 3 * eps α β) • T.lamb β'), ← δR]
    exact add_mem (δd α 6 _ (bi_mem _ Rd _ _)).1 (Submodule.smul_mem _ _ (δd β' 6 _ φd.2).2)
  · refine mem_of_components (X := fun μ => T.Jb μ α) _ (fun β β' => ?_) μ
    change T.bi (fun μ => T.Jb μ α) β β' ∈ _
    have : T.bi (fun μ => T.Jb μ α) β β' = (4 * T.rb / 3 * epsd α β') • T.lam β - T.δb α (T.bi T.R β β') := by
      rw [δbR]; abel
    rw [this]
    exact sub_mem (Submodule.smul_mem _ _ (δd β 6 _ φd.1).1) (δd α 6 _ (bi_mem _ Rd _ _)).2

theorem Θ_dim (a0 : (T.a : ℂ) ≠ 0) (dd : ∀ μ n, ∀ V ∈ T.dim n, T.der μ V ∈ T.dim (n + 2))
    (δd : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1))
    (Rd : ∀ μ, T.R μ ∈ T.dim 6) (Jd : ∀ μ α, T.J μ α ∈ T.dim 7)
    (δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
      (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)) : ∀ μ ν, T.Θ μ ν ∈ T.dim 8 := by
  intro μ ν
  have dR (ν μ) : T.der ν (T.R μ) ∈ T.dim 8 := dd ν 6 _ (Rd μ)
  have c1 : T.C1 μ ν ∈ T.dim 8 := by
    refine sub_mem (dR _ _) ?_
    split_ifs
    · exact Submodule.sum_mem _ fun μ _ => dR μ μ
    · exact zero_mem _
  have c3 : T.C3 μ ν ∈ T.dim 8 :=
    Submodule.sum_mem _ fun ρ _ => Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (dR _ _)
  have x := mem_of_components (X := fun ν => T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν) (T.dim 8)
    (fun α α' => by
      have := (δd α' 7 _ (Jd μ α)).2
      rw [δbJ] at this
      exact (Submodule.smul_mem_iff _ a0).mp this) ν
  have := sub_mem (sub_mem x (Submodule.smul_mem _ (1 / 4 : ℂ) c3)) (Submodule.smul_mem _ (1 / 2 : ℂ) c1)
  rwa [add_sub_cancel_right, add_sub_cancel_right] at this

section

/-! ## Operators that vanish -/

/-- A smooth vector orthogonal to the local vectors is zero. -/
theorem ortho (hf : FieldsWithDer T) (u : T.U.smooth)
    (h : ∀ w ∈ T.localVectors, ⟪(w : T.H), (u : T.H)⟫_ℂ = 0) : u = 0 := by
  by_contra hn
  have p : 0 < ‖(u : T.H)‖ := norm_pos_iff.mpr (by simpa using hn)
  obtain ⟨w, hw, hd⟩ := hf.cyclic u 0 _ p
  rw [GoT.Point.energy_zero] at hd
  have e : ⟪((u - w : T.U.smooth) : T.H), (u : T.H)⟫_ℂ = ⟪(u : T.H), (u : T.H)⟫_ℂ := by
    rw [Submodule.coe_sub, inner_sub_left, h w hw, sub_zero]
  have b := norm_inner_le_norm (𝕜 := ℂ) ((u - w : T.U.smooth) : T.H) (u : T.H)
  rw [e, inner_self_eq_norm_sq_to_K] at b
  have b' : ‖(u : T.H)‖ ^ 2 ≤ ‖((u - w : T.U.smooth) : T.H)‖ * ‖(u : T.H)‖ := by simpa using b
  nlinarith

/-! ## Charges -/

section

variable (hf : FieldsWithDer T) (sp : ChargeSpinT T)

include sp in
theorem par_δ (α V) : T.par (T.δ α V) = -T.δ α (T.par V) := by
  have := sp.spin (-1) (-1) α V
  rw [GoT.inv_neg_one] at this
  fin_cases α <;> simpa [Fin.sum_univ_two, Theory.par] using this

include sp in
theorem par_δb (α V) : T.par (T.δb α V) = -T.δb α (T.par V) := by
  have := sp.spinb (-1) (-1) α V
  rw [GoT.inv_neg_one] at this
  fin_cases α <;> simpa [Fin.sum_univ_two, Theory.par] using this

include hf in
/-- `[gen_e, φ_V(f)] = -φ_V(∂_e f)`, as `GoT.Deriv.gen_field` but from `Fields` only. -/
theorem gen_field (e : E4) (V : T.L) (f : Test) :
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f) := by
  refine LinearMap.ext fun v => Move.ext_weak T.U fun w => ?_
  let L : Test →ₗ[ℂ] T.H :=
    T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ w) ∘ₗ T.field (T.star V)
  have hL (g) : L g = (T.field (T.star V) g w : T.H) := rfl
  obtain ⟨N, hN⟩ := hf.field_bound (T.star V)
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
    have m := hf.field_trans V (r • e) f (f.compSubConstCLM ℂ (r • e)) (fun y => by simp) v
    rw [m, hf.field_star V _ (Deriv.tr (r • e) (Deriv.cj f)) (fun x => rfl)]
    rfl
  rw [eq] at d1
  have k := d2.unique d1
  have t0 : T.U.trans ((0 : ℝ) • e) (v : T.H) = v := by rw [zero_smul, Move.trans_zero]
  rw [t0, zero_smul, Deriv.tr_zero, inner_zero_left,
    add_zero, inner_neg_left, hL, hL, Deriv.ld_cj, ← hf.field_star V f (Deriv.cj f) (Deriv.cj_apply f),
    ← hf.field_star V _ (Deriv.cj (∂_{e} f)) (Deriv.cj_apply _)] at k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_neg, inner_sub_right, inner_neg_right]
  rw [k]
  ring

include hf in
/-- `[P_μ, φ_V(h)]` is the field of `∂_μ V`, up to a factor. -/
theorem P_field (μ) (V : T.L) (f : Test) :
    T.U.P μ * T.field V f = T.field V f * T.U.P μ + (if μ = 0 then -1 else I : ℂ) • T.field (T.der μ V) f := by
  have g := gen_field hf (EuclideanSpace.single μ 1) V f
  have d := hf.field_der V μ f _ (GoT.dt_apply μ f)
  refine LinearMap.ext fun v => ?_
  have g := congrArg (fun X : Module.End ℂ T.U.smooth => X v) g
  change T.U.gen _ (T.field V f v) - T.field V f (T.U.gen _ v) = -(T.field V (GoT.dt μ f) v) at g
  rw [d]
  change (if μ = 0 then -I else I : ℂ) • T.U.gen _ (T.field V f v) =
    T.field V f ((if μ = 0 then -I else I : ℂ) • T.U.gen _ v) + (if μ = 0 then -1 else I : ℂ) •
      (if μ = 0 then -I else -1 : ℂ) • T.field V (GoT.dt μ f) v
  rw [map_smul, sub_eq_iff_eq_add.mp g]
  split_ifs <;> module

end

end


end LatticeDag.Charges
