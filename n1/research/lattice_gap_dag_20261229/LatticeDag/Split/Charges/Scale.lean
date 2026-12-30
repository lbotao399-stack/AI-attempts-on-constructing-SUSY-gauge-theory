import LatticeDag.Split.Charges.Supply
import GoT.Proof.SymbolBound
import LatticeDag.Mirror

/-!
# `ChargeScale`: `a > 0` is a theorem, and the dimensions are a condition on the names

`a ≥ 0`, because `a ⟨v, H v⟩` is a sum of norms of `Q v` and `Q̄ v`. If `a = 0`, then all variations are zero, hence `F = F̄ = 0`, and
`PowerDecay` contradicts `LogLower`.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Action

open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges

theorem energy_nonneg {T : Theory} (hr : Relativity T) (v : T.U.smooth) : 0 ≤ (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re := by
  have := GoT.Energy.lower T.U GoT.Proof.SymbolBound hr.spectrum (a := 0) le_rfl v 0 (by simp [GoT.Band.smear_apply])
    (fun p => ⟨0, le_rfl, zero_le_one, by simp [PoincareRep.symbol]⟩) (fun p hp h => absurd hp.1 (not_le.2 h))
  simpa using this

/-- If `a ≤ 0`, all variations vanish. -/
theorem variations_zero {T : Theory} (hf : Fields T) (hr : Relativity T) (inj : FieldInjective T) (sp : ChargeSpinT T) (ca : ChargeActionT T)
    (la : LabelAlgebraT T) (ha : T.a ≤ 0) (α : Fin 2) : T.δ α = 0 ∧ T.δb α = 0 := by
  have sq (α : Fin 2) (v : T.U.smooth) : (⟪(v : T.H), ((T.Q α * T.Qb α + T.Qb α * T.Q α) v : T.H)⟫_ℂ).re =
      -(‖(T.Q α v : T.H)‖ ^ 2 + ‖(T.Qb α v : T.H)‖ ^ 2) := by
    have s' : ∀ v w : T.U.smooth, ⟪(w : T.H), (T.Q α v : T.H)⟫_ℂ = -⟪(T.Qb α w : T.H), (v : T.H)⟫_ℂ := fun v w => by
      have := congrArg conj (ca.star α w v)
      rw [inner_conj_symm, map_neg, inner_conj_symm] at this
      rw [this, neg_neg]
    rw [LinearMap.add_apply, Submodule.coe_add, inner_add_right, Module.End.mul_apply, Module.End.mul_apply, s' (T.Qb α v) v,
      ca.star α (T.Q α v) v, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [Complex.add_re, Complex.neg_re, RCLike.re_eq_complex_re]; ring
  have tot (v : T.U.smooth) : ∑ α, (T.Q α * T.Qb α + T.Qb α * T.Q α) v = (-(2 * T.a : ℝ) : ℂ) • T.U.P 0 v := by
    simp only [Fin.sum_univ_two, charge_mixed hf sp ca la.mixed]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Fin.sum_univ_four]
    simp [pauli]
    match_scalars <;> push_cast <;> ring_nf <;> rfl
  have z (v : T.U.smooth) : T.Q α v = 0 ∧ T.Qb α v = 0 := by
    have h := congrArg (fun u : T.U.smooth => (⟪(v : T.H), (u : T.H)⟫_ℂ).re) (tot v)
    simp only [Fin.sum_univ_two, Submodule.coe_add, inner_add_right, Complex.add_re, sq, Submodule.coe_smul, inner_smul_right] at h
    rw [show (-(2 * T.a : ℝ) : ℂ) = ((-(2 * T.a) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul] at h
    have p := mul_nonneg (show 0 ≤ -(2 * T.a) by linarith) (energy_nonneg hr v)
    have q (β : Fin 2) : ‖(T.Q β v : T.H)‖ ^ 2 + ‖(T.Qb β v : T.H)‖ ^ 2 = 0 := by
      fin_cases β <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith [sq_nonneg ‖(T.Q 0 v : T.H)‖, sq_nonneg ‖(T.Qb 0 v : T.H)‖,
        sq_nonneg ‖(T.Q 1 v : T.H)‖, sq_nonneg ‖(T.Qb 1 v : T.H)‖]
    have q := q α
    constructor <;> refine Subtype.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)) <;>
      nlinarith [sq_nonneg ‖(T.Q α v : T.H)‖, sq_nonneg ‖(T.Qb α v : T.H)‖]
  have Q0 : T.Q α = 0 := LinearMap.ext fun v => (z v).1
  have Qb0 : T.Qb α = 0 := LinearMap.ext fun v => (z v).2
  exact ⟨LinearMap.ext fun V => inj _ fun h _ => by rw [← (ca.variation α V h).1, Q0]; simp,
    LinearMap.ext fun V => inj _ fun h _ => by rw [← (ca.variation α V h).2, Qb0]; simp⟩

variable {P : Programme} {E : Euclid P}

/-- **`a > 0`.** -/
theorem a_pos (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (sp : ChargeSpin P) (ca : ChargeAction P) (la : LabelAlgebra P)
    (pd : PowerDecay P) (ll : LogLower P) (s) (e : EnergyZero (P.limit s).T) : 0 < (P.limit s).T.a := by
  by_contra n
  have B := built l c chosen s
  have z := variations_zero B.fields B.relativity (mixtureInjective_of_leaves l c chosen s) (sp s e) (ca s e) (la s e) (not_lt.1 n)
  have F0 : (P.limit s).T.F = 0 := by simp [Theory.F, (z 0).1]
  have Fb0 : (P.limit s).T.Fb = 0 := by simp [Theory.Fb, (z 0).2]
  obtain ⟨V, hV⟩ := B.onto (P.limit s).T.φ
  obtain ⟨Vb, hVb⟩ := B.onto (P.limit s).T.φb
  obtain ⟨f, g, o, l⟩ := ll s e
  obtain ⟨b, hb, l⟩ := l V Vb hV hVb
  obtain ⟨c, hc, C, d⟩ := pd s e (by rw [F0, smul_zero]) (by rw [Fb0, smul_zero]) V Vb hV hVb f g o
  exact no_log hb hc d l

/-- **Condition on the list of names**, as `Xi.PlusName`. The dimensions of the multiplet, and a variation has one half more than the field.
Source: OA `overlap_schedule_symmetry_dec26.md` Theorem 1: "$\mathsf Q_\alpha,\bar{\mathsf Q}_{\dot\alpha}:\mathcal Q_{\bar w}\to\mathcal Q_{\bar w+1/2}$". -/
structure NameDims (n : Names) : Prop where
  φ : n.φ ∈ Label.dim 6
  φb : n.φb ∈ Label.dim 6
  R : ∀ μ, n.R μ ∈ Label.dim 6
  δ : ∀ α k, ∀ V ∈ Label.dim k, n.δ α V ∈ Label.dim (k + 1) ∧ n.δb α V ∈ Label.dim (k + 1)

theorem dims_of_names {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (B : Built S G o M) {n : Names} (h : HasNames n M) (d : NameDims n) :
    (M.T.φ ∈ M.T.dim 6 ∧ M.T.φb ∈ M.T.dim 6) ∧ (∀ μ, M.T.R μ ∈ M.T.dim 6) ∧
      ∀ α k, ∀ V ∈ M.T.dim k, M.T.δ α V ∈ M.T.dim (k + 1) ∧ M.T.δb α V ∈ M.T.dim (k + 1) := by
  simp only [B.dim]
  refine ⟨⟨⟨_, d.φ, h.φ⟩, ⟨_, d.φb, h.φb⟩⟩, fun μ => ⟨_, d.R μ, h.R μ⟩, ?_⟩
  rintro α k _ ⟨V, hV, rfl⟩
  exact ⟨⟨_, (d.δ α k V hV).1, h.δ α V⟩, ⟨_, (d.δ α k V hV).2, h.δb α V⟩⟩

/-- **The leaf `ChargeScale`.** -/
theorem chargeScale_of_names (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) {n : Names} (named : Named P n) (dims : NameDims n)
    (sp : ChargeSpin P) (ca : ChargeAction P) (la : LabelAlgebra P) (pd : PowerDecay P) (ll : LogLower P) : ChargeScale P := fun s e =>
  ⟨a_pos l c chosen sp ca la pd ll s e, (dims_of_names (built l c chosen s) (named s) dims).2.2⟩

end LatticeDag.Action
