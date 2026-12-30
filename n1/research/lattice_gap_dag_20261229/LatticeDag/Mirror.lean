import LatticeDag.Charges
import GoT.Proof.StaticField

/-!
# The two anomaly terms vanish together

`mirrorAnomaly_of_leaves` proves `MirrorAnomaly` from leaves that `final_of_leaves` has anyway. The note uses the
reflection of one axis instead.

If `r̄ F = 0`, the two traces give `2 a tr Θ = -r F̄`. So `X = tr Θ` is a variation under `Q̄` and is killed by both `Q̄`.
Since `X` is real and bosonic, the adjoint relation shows that `Q` kills it too. Then the algebra gives `∂_μ X = 0`,
so `X(h)` depends only on `∫ h` and commutes with every local field. Finally `X(h) Ω = Q̄ Y(h) Ω` is orthogonal to
itself, because `Q X(h) Ω = 0`. Uniqueness of the vacuum is not used.
-/

noncomputable section

open scoped ComplexConjugate SchwartzMap InnerProductSpace
open MeasureTheory Complex GoT GoT.Theory LatticeGap

namespace LatticeDag.Charges

variable {T : Theory}

/-- A bosonic label without derivatives whose field kills the vacuum is zero. -/
theorem static_zero (hf : Fields T) (gl : Locality T)
    (inj : ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0) {X : T.L}
    (s : ∀ μ, T.der μ X = 0) (e : T.par X = X) (z : ∀ h, T.field X h T.Ω = 0) : X = 0 := by
  have dz (μ) (f : Test) : T.field X (dt μ f) = 0 := by
    have := hf.field_der X μ f _ (dt_apply μ f)
    rw [s μ, map_zero, LinearMap.zero_apply] at this
    exact (smul_eq_zero.mp this.symm).resolve_left (by split_ifs <;> simp)
  have comm (h : Test) (W : T.L) (g : Test) (hg : HasCompactSupport g) :
      T.field X h * T.field W g = T.field W g * T.field X h := by
    obtain ⟨k, one, sp⟩ := StaticField.exists_far g hg
    rw [StaticField.eq_integral (T.field X) dz k one h, smul_mul_assoc, mul_smul_comm, gl.local_even X W e k g sp]
  have loc (h : Test) : ∀ v ∈ T.localVectors, T.field X h v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      induction l with
      | nil => simpa using z h
      | cons p l ih =>
        have := congrArg (fun B : Module.End ℂ T.U.smooth => B ((l.map fun p => T.field p.1 p.2).prod T.Ω))
          (comm h p.1 p.2 (hl p (by simp)))
        simp only [Module.End.mul_apply] at this
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply, this,
          ih fun q hq => hl q (List.mem_cons_of_mem _ hq), map_zero]
  refine inj X fun h _ => LinearMap.ext fun v => ortho hf _ fun w hw => ?_
  have ad := hf.field_star X h (Deriv.cj h) (Deriv.cj_apply h)
  have : T.field (T.star X) (Deriv.cj h) w = 0 := ortho hf _ fun y hy => by
    rw [← inner_conj_symm, ← ad, loc h y hy]; simp
  rw [ad, this]; simp

/-- A real bosonic label `X = d₀ Y` that is killed by both `d` is zero. Here `A` and `B` are the two kinds of
charges in either order, and `d` and `e` are their actions on labels. -/
theorem closed_exact_zero (hf : Fields T) (gl : Locality T)
    (inj : ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0)
    {A B : Fin 2 → Module.End ℂ T.U.smooth} {d e : Fin 2 → Module.End ℂ T.L}
    (st : ∀ α (v w : T.U.smooth), ⟪(w : T.H), (A α v : T.H)⟫_ℂ = -⟪(B α w : T.H), (v : T.H)⟫_ℂ)
    (vA : ∀ α, A α T.Ω = 0) (vB : ∀ α, B α T.Ω = 0)
    (hA : ∀ α V (h : Test), A α * T.field V h - T.field (T.par V) h * A α = T.field (d α V) h)
    (hB : ∀ α V (h : Test), B α * T.field V h - T.field (T.par V) h * B α = T.field (e α V) h)
    {X Y : T.L} (real : T.star X = X) (even : T.par X = X) (dX : ∀ α, d α X = 0) (ex : X = d 0 Y)
    (der : (∀ α, d α X = 0) → (∀ α, e α X = 0) → ∀ μ, T.der μ X = 0) : X = 0 := by
  have ts α (v w : T.U.smooth) : ⟪(w : T.H), (B α v : T.H)⟫_ℂ = -⟪(A α w : T.H), (v : T.H)⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (A α w : T.H), st, map_neg, neg_neg]
  have eX α : e α X = 0 := inj _ fun h _ => LinearMap.ext fun v => ortho hf _ fun w _ => by
    have ad := hf.field_star X h (Deriv.cj h) (Deriv.cj_apply h)
    rw [real] at ad
    have c := congrArg (fun Z : Module.End ℂ T.U.smooth => Z w) (hA α X (Deriv.cj h))
    simp only [dX, even, map_zero, LinearMap.zero_apply, LinearMap.sub_apply, Module.End.mul_apply] at c
    rw [← hB, even, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Submodule.coe_sub,
      inner_sub_right, ts, ad, ad, ts, sub_eq_zero.mp c, sub_self]
  refine static_zero hf gl inj (der dX eX) even fun h => ?_
  have a := congrArg (fun Z : Module.End ℂ T.U.smooth => Z T.Ω) (hA 0 Y h)
  have b := congrArg (fun Z : Module.End ℂ T.U.smooth => Z T.Ω) (hB 0 X h)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, vA, vB, map_zero, sub_zero, ← ex, eX,
    LinearMap.zero_apply] at a b
  have n : ⟪(T.field X h T.Ω : T.H), (T.field X h T.Ω : T.H)⟫_ℂ = 0 := by
    nth_rw 2 [← a]
    rw [st, b]; simp
  exact Subtype.ext (inner_self_eq_zero.mp n)

/-- The two anomaly terms of one theory vanish together. `t` and `t'` are the two traces. -/
theorem terms_vanish_together (hf : Fields T) (gl : Locality T)
    (inj : ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0) (a0 : (T.a : ℂ) ≠ 0)
    (hc : LatticeGap.Charges T) (la : LabelAlgebraT T) (sp : ChargeSpinT T) (cl : ChiralLabelsT T) (re : ReflectionT T)
    (t : ∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = -(T.rb / T.a) • T.F)
    (t' : ∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = -(T.r / T.a) • T.Fb) :
    T.rb • T.F = 0 ↔ T.r • T.Fb = 0 := by
  set X := ∑ μ, T.Θ μ μ with hX
  have real : T.star X = X := by rw [hX, map_sum]; exact Finset.sum_congr rfl fun μ _ => by simp [re.Θ_star]
  have der (d : ∀ α, T.δ α X = 0) (d' : ∀ α, T.δb α X = 0) : ∀ μ, T.der μ X = 0 :=
    LocalStress.components fun α β => by
      have := la.mixed α β X
      rw [d, d', map_zero, map_zero, add_zero] at this
      simpa [dd] using (smul_eq_zero.mp this.symm).resolve_left a0
  have st α (v w : T.U.smooth) : ⟪(w : T.H), (T.Q α v : T.H)⟫_ℂ = -⟪(T.Qb α w : T.H), (v : T.H)⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (T.Qb α w : T.H), hc.charge_star, map_neg, neg_neg]
  -- squares of the charges on labels
  have sq {d : Fin 2 → Module.End ℂ T.L} (an : ∀ α β V, d α (d β V) + d β (d α V) = 0) (V) :
      ∀ α, d α (d 0 (d 1 V)) = 0 := by
    have q α W : d α (d α W) = 0 := by
      have := an α α W; rw [← two_smul ℂ] at this; exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    intro α
    fin_cases α
    · exact q 0 _
    · change d 1 (d 0 (d 1 V)) = 0
      rw [eq_neg_of_add_eq_zero_left (an 1 0 (d 1 V)), q, map_zero, neg_zero]
  constructor
  · intro h
    have x : X = (T.r / T.a) • T.δb 0 (T.δb 1 T.φb) := by
      have h' : (T.rb / T.a) • T.F = 0 := by rw [div_eq_inv_mul, mul_smul, h, smul_zero]
      simp only [Fb, lamb] at t'
      linear_combination (norm := module) (1 / 2 : ℂ) • t + (1 / 2 : ℂ) • t' - (1 / 2 : ℂ) • h'
    have x0 : X = 0 := closed_exact_zero (Y := (T.r / T.a) • T.δb 1 T.φb) hf gl inj hc.charge_star
      (fun α => (hc.charge_vacuum α).2) (fun α => (hc.charge_vacuum α).1) (fun α V h => (hc.variation α V h).2)
      (fun α V h => (hc.variation α V h).1) real
      (by rw [x, map_smul, par_δb sp, par_δb sp, map_neg, neg_neg, Theory.par, (cl.φ_scalar _).2])
      (fun α => by rw [x, map_smul, sq la.antib, smul_zero]) (by rw [x, map_smul]) fun d d' => der d' d
    rw [x0] at x
    have := (smul_eq_zero.mp x.symm)
    have y : T.r • T.δb 0 (T.δb 1 T.φb) = 0 := by
      rcases this with q | q
      · rw [(div_eq_zero_iff.mp q).resolve_right a0, zero_smul]
      · rw [q, smul_zero]
    simp only [Fb, lamb]
    rw [smul_comm, y, smul_zero]
  · intro h
    have x : X = -(T.rb / T.a) • T.δ 0 (T.δ 1 T.φ) := by
      have h' : (T.r / T.a) • T.Fb = 0 := by rw [div_eq_inv_mul, mul_smul, h, smul_zero]
      simp only [F, lam] at t
      linear_combination (norm := module) (1 / 2 : ℂ) • t + (1 / 2 : ℂ) • t' - (1 / 2 : ℂ) • h'
    have x0 : X = 0 := closed_exact_zero (Y := -(T.rb / T.a) • T.δ 1 T.φ) hf gl inj st
      (fun α => (hc.charge_vacuum α).1) (fun α => (hc.charge_vacuum α).2) (fun α V h => (hc.variation α V h).1)
      (fun α V h => (hc.variation α V h).2) real
      (by rw [x, map_smul, par_δ sp, par_δ sp, map_neg, neg_neg, Theory.par, (cl.φ_scalar _).1])
      (fun α => by rw [x, map_smul, sq la.anti, smul_zero]) (by rw [x, map_smul]) der
    rw [x0] at x
    have y : T.rb • T.δ 0 (T.δ 1 T.φ) = 0 := by
      rcases smul_eq_zero.mp x.symm with q | q
      · rw [(div_eq_zero_iff.mp (neg_eq_zero.mp q)).resolve_right a0, zero_smul]
      · rw [q, smul_zero]
    simp only [F, lam]
    rw [smul_comm, y, smul_zero]

variable {P : Programme}

/-- **`MirrorAnomaly` from the leaves.** -/
theorem mirrorAnomaly_of_leaves (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (inj : MixtureInjective P) (al : LabelAlgebra P) (sp : ChargeSpin P)
    (cl : ChiralLabels P) (cv : CurrentVariations P) (re : Reflection P) : MirrorAnomaly P := fun s e =>
  have d := TraceBalance.derive (seed_of_leaves fo gl lo su inj cl cv s e) (spinData_of_leaves su cv s e)
  terms_vanish_together (fo s).2 (gl s e) (inj s e) (Complex.ofReal_ne_zero.mpr (su s e).1.a_pos.ne') (su s e).2
    (al s e) (sp s e) (cl s e) (re s e) d.1 d.2.1

end LatticeDag.Charges
