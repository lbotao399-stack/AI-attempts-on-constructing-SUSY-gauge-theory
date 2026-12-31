import GapOfTheory
import GapFromTarget.Labels
import GoT.Proof.RealFormDense
import LatticeDag.Mirror

/-!
# The three lists give `GoT.Core` and the mass gap

`joins`: `Target T`, `Steps T`, `Extra T` give `Core` for `T` with the right number `r̄` of the mirror equations. `gap`: they give `MassGap T`.
Both are implications. None of the listed properties is proved here for any theory.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Action LatticeDag.Charges

namespace GapFromTarget

variable {T : Theory}

/-! ## The multiplet -/

theorem dD : Stmt.RealFormDense := GoT.Proof.RealFormDense

theorem labels (h : Kin T) : LabelAlgebraT T := by
  obtain ⟨_, _, _, a, b, m, d, e⟩ := labelAlgebra h
  exact ⟨a, b, m, e, fun α μ V => (d α μ V).2⟩

theorem spins (h : Kin T) : ChargeSpinT T :=
  ⟨fun A B α V => (rotationCovariance h dD A B V).2.1 α, fun A B α V => (rotationCovariance h dD A B V).2.2 α⟩

theorem charges (h : Kin T) : LatticeGap.Charges T := { h with }

theorem relativity (h : Kin T) : Relativity T := relativity_of_unique h.vacuum_trans h.vacuum_unique h.spectrum h.field_lor

theorem φb_eq (h : Kin T) : ∃ c : ℂ, T.φb = c • T.star T.φ := by
  obtain ⟨c, c0, e⟩ := h.mirror.φ
  exact ⟨c⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

theorem conjSL (A : SL2) : ∃ A' : SL2, A'.1 = A.1.map conj := ⟨⟨A.1.map conj, by
  have := RingHom.map_det (starRingEnd ℂ) A.1
  rw [A.2, map_one] at this; exact this.symm⟩, rfl⟩

theorem φb_scalar (h : Kin T) (H : HalfT T) (g) : T.rot g T.φb = T.φb := by
  obtain ⟨c, e⟩ := φb_eq h
  obtain ⟨A, B⟩ := g
  obtain ⟨A', hA⟩ := conjSL A
  obtain ⟨B', hB⟩ := conjSL B
  have k := (adjointAlgebra h dD).2.2.2.2 B' A' B A T.φ (by rw [hB]; ext; simp) (by rw [hA]; ext; simp)
  rw [H.φ_scalar] at k
  rw [e, map_smul, ← k]

theorem chiralLabels (h : Kin T) (H : HalfT T) : ChiralLabelsT T := by
  obtain ⟨c, e⟩ := φb_eq h
  refine ⟨⟨h.φ_dim, ?_⟩, h.R_dim, fun g => ⟨H.φ_scalar g, φb_scalar h H g⟩, H.R_vector, fun α => ⟨H.chiral α, ?_⟩⟩
  · rw [e]; exact Submodule.smul_mem _ _ (h.star_dim 6 _ h.φ_dim)
  · have a := (((adjointAlgebra h dD).2.2.2.1 α T.φ).2).symm
    rw [H.chiral, map_zero, show T.par T.φ = T.φ from H.φ_scalar _] at a
    rw [e, map_smul, a, smul_zero]

theorem par_R (H : HalfT T) (μ) : T.par (T.R μ) = T.R μ := by
  refine WardLabels.comp_eq (X := fun μ => T.par (T.R μ)) (Y := T.R) (fun b b' => ?_) μ
  have e := H.R_vector (-1) (-1) b b'
  rw [GoT.inv_neg_one] at e
  have e' : T.bi (fun μ => T.par (T.R μ)) b b' = T.rot (-1, -1) (T.bi T.R b b') := by
    simp only [Theory.bi, map_sum, map_smul, Theory.par]
  refine e'.trans (e.trans ?_)
  fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two] <;> rfl

theorem par_J (h : Kin T) (H : HalfT T) (μ α) : T.par (T.J μ α) = -T.J μ α := by
  refine WardLabels.comp_eq (X := fun μ => T.par (T.J μ α)) (Y := fun μ => -T.J μ α) (fun b b' => ?_) μ
  have e : T.bi (fun μ => T.J μ α) b b' = T.δ α (T.bi T.R b b') + (4 * T.r / 3 * eps α b) • T.lamb b' := by rw [H.δR]; abel
  have pR : T.par (T.bi T.R b b') = T.bi T.R b b' := by simp only [Theory.bi, map_sum, map_smul, par_R H]
  have l : T.bi (fun μ => T.par (T.J μ α)) b b' = T.par (T.bi (fun μ => T.J μ α) b b') := by simp only [Theory.bi, map_sum, map_smul]
  have r : T.bi (fun μ => -T.J μ α) b b' = -T.bi (fun μ => T.J μ α) b b' := by simp [Theory.bi, Finset.sum_neg_distrib]
  change T.bi (fun μ => T.par (T.J μ α)) b b' = T.bi (fun μ => -T.J μ α) b b'
  rw [l, r, e, map_add, map_smul, par_δ h, pR, Theory.lamb, par_δb h, show T.par T.φb = T.φb from φb_scalar h H _]
  module

/-- The mirror equations. -/
theorem variations (h : Kin T) (H : HalfT T) : ∃ rb, CurrentVariationsT (withNumbers T T.a T.r rb) := by
  have A := adjointAlgebra h dD
  exact variations_of_half h.fields h.field_injective h.mirror H A.1 (par_R H) (φb_scalar h H _) (par_J h H)
    (fun V => (star_rot_lor h (-1) (-1) conj_neg_one V).symm) (fun α V => (A.2.2.2.1 α V).1)

theorem core_of_clauses {T : Theory} (l : LabelClauses T) (o : Operators T) (u : VacuumUnique T)
    (i : FieldInjective T) (e : Nonempty (T.ShortDistance 10 10))
    (r : ∃ S : T.ShortDistance 6 6, T.RingRelation S) (c : Condensate T) : Core T :=
  { l.spaces, l.rotations, l.charges, l.multiplet, l.anomaly, o.fields, o.locality, o.relativity,
    o.charges with
    curl_exact := l.curl
    rotation_trivial := l.rotation_trivial
    stress_charge := o.stress
    vacuum_unique := u
    field_injective := i
    expansion := e
    ring := r
    condensate := c }

/-- **All clauses of `Core`**, when `T.r̄` is the number of the mirror equations. -/
theorem core_of (h : Kin T) (x : Extra T) (v : CurrentVariationsT T) : Core T := by
  have a0 : (T.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.a_pos.ne'
  have hf := h.fields
  have cl := chiralLabels h x.half
  have re : ReflectionT T := reflection_of_mirror h.mirror (adjointAlgebra h dD).1
  have s : LocalStress.Seed T := { h, cl, v with }
  have sd : TraceBalance.SpinData T := ⟨h.charge_anti, v.J_trace, v.Jb_trace⟩
  have d := TraceBalance.derive s sd
  have cc := TraceBalance.conserved s { cl, h with } sd
  have j := J_dim h.δ_dim cl.φ_dim cl.R_dim v.δR v.δbR
  have both := terms_vanish_together hf h.toLocality h.field_injective a0 (charges h) (labels h) (spins h) cl re d.1 d.2.1
  have key : ¬(T.rb • T.F = 0 ∧ T.r • T.Fb = 0) := by
    rintro ⟨p, q⟩
    refine x.trace_ne ?_
    have e1 := d.1
    have e2 := d.2.1
    have p' : -(T.rb / T.a) • T.F = 0 := by rw [show -(T.rb / T.a) = -(1 / T.a : ℂ) * T.rb by ring, mul_smul, p, smul_zero]
    have q' : -(T.r / T.a) • T.Fb = 0 := by rw [show -(T.r / T.a) = -(1 / T.a : ℂ) * T.r by ring, mul_smul, q, smul_zero]
    rw [p'] at e1
    rw [q'] at e2
    have : (2 : ℂ) • ∑ μ, T.Θ μ μ = 0 := by
      rw [two_smul]
      linear_combination (norm := module) e1 + e2
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have n1 : T.rb • T.F ≠ 0 := fun e => key ⟨e, both.1 e⟩
  have n2 : T.r • T.Fb ≠ 0 := fun e => key ⟨both.2 e, e⟩
  refine core_of_clauses ⟨h.toLabelSpacesWithDim, h.toLabelRotations, ⟨h.a_pos, h.δ_dim⟩, ?_, ⟨fun e => n2 (by rw [e, zero_smul]), fun e => n1 (by rw [e, zero_smul])⟩,
    x.curl.exact, x.rotation_trivial⟩ ⟨hf, h.toLocality, relativity h, charges h, LocalStress.stress_from_one s h.one⟩ h.vacuum_unique h.field_injective x.expansion x.ring x.condensate
  exact { cl, re, v with
    J_dim := j
    Θ_dim := Θ_dim a0 h.der_dim h.δ_dim cl.R_dim (fun μ α => (j μ α).1) v.δbJ
    trace := d.1
    trace_mirror := d.2.1
    F_ne := fun e => n1 (by rw [e, smul_zero])
    Fb_ne := fun e => n2 (by rw [e, smul_zero])
    Θ_symm := d.2.2
    Θ_conserved := cc.2.2 }

/-- The three lists do not mention `r̄`. -/
theorem Target.numbers (h : Target T) (rb) : Target (withNumbers T T.a T.r rb) := { h with }

theorem Steps.numbers (h : Steps T) (rb) : Steps (withNumbers T T.a T.r rb) :=
  { h with
    toLabelSpacesWithDim := { h.toLabelSpacesWithDim with }
    toLabelRotations := { h.toLabelRotations with }
    toLocality := { h.toLocality with }
    mirror := { h.mirror with } }

theorem Extra.numbers (h : Extra T) (rb) : Extra (withNumbers T T.a T.r rb) where
  half := { h.half with }
  trace_ne := h.trace_ne
  curl := h.curl
  rotation_trivial := h.rotation_trivial
  expansion := h.expansion.map fun S => { S with }
  ring := by
    obtain ⟨S, hS⟩ := h.ring
    exact ⟨{ S with }, hS⟩
  condensate := h.condensate

/-- **The three lists give `Core`**, for the right number `r̄`. -/
theorem joins (t : Target T) (s : Steps T) (x : Extra T) : ∃ rb, Core (withNumbers T T.a T.r rb) := by
  obtain ⟨rb, v⟩ := variations { t, s with } x.half
  exact ⟨rb, core_of { t.numbers rb, s.numbers rb with } (x.numbers rb) v⟩

/-- **The three lists give the mass gap.** -/
theorem gap (t : Target T) (s : Steps T) (x : Extra T) : MassGap T := by
  obtain ⟨rb, h⟩ := joins t s x
  exact gapOfCore (withNumbers T T.a T.r rb) h

end GapFromTarget
