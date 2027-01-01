import LatticeDag.Split.Charges.Half

/-!
# From the constructed theory to the mass gap: three lists of properties

All three speak of one `T : GoT.Theory`; its type `T.L` of field labels is arbitrary.

- `Target T`: what `Paper.SuperYangMills` (#1639) records for almost every sector, written in the frame of `GoT`.
- `Steps T`: what the text of the thirty steps says and the target does not record: all local fields, their dimensions, rotations and variations.
- `Extra T`: the rest.

The sorting into the three lists is a reading of the article. Lean checks only that together they suffice (`Theorem.lean`).
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Action LatticeDag.Charges

namespace GapFromTarget

/-- **(a) Recorded in the target**: `QuantumTheory` with `IsWightman`, and the charges of `Supersymmetry`. -/
structure Target (T : Theory) : Prop where
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  vacuum_unique : VacuumUnique T
  a_pos : 0 < T.a
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)

/-- **(b) In the text of the steps, not in the target**: all local fields of the notes with dimension, adjoint, rotations, locality,
and the action of the charges on them (Steps 14, 19, 20, 23, 27). -/
structure Steps (T : Theory) : Prop extends LabelSpacesWithDim T, LabelRotations T, Locality T where
  /-- Labels are taken modulo fields that act as zero. -/
  field_injective : FieldInjective T
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_der : ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -I else -1) • T.field V h'
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  /-- The vectors made by the fields are dense in the norm of the Hilbert space. -/
  dense : LocalCore.Total T.U T.localVectors
  δ_dim : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1)
  variation : ∀ α V (h : Test),
    T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h
  φ_dim : T.φ ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  /-- `φ̄, J̄` are the adjoints of `φ, J`; `R` and `Θ` are real. -/
  mirror : MirrorT T
  /-- For each size, one localized charge of the supercurrent acts on every local field as the variation. -/
  one : LocalStress.OneWard T

/-- The curl `∂_{1+} J̄_{2+,+} - ∂_{2+} J̄_{1+,+}` of the mirror current is `Q̄_-` of a scalar. This is `CurlExact` without the normalization by `r̄`. -/
def CurrentCurl (T : Theory) : Prop :=
  ∃ B ∈ T.dim 8, T.LeftScalar 4 B ∧
    (∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) B = B) ∧
    T.dd 0 1 (T.bi (fun μ => T.Jb μ 1) 1 1) - T.dd 1 1 (T.bi (fun μ => T.Jb μ 1) 0 1) = T.δb 0 B

theorem CurrentCurl.exact {T : Theory} (h : CurrentCurl T) : CurlExact T := by
  obtain ⟨B, a, b, c, d⟩ := h
  refine ⟨(3 / (2 * T.rb * T.a * epsd 0 1)) • B, Submodule.smul_mem _ _ a, ⟨fun A => by rw [map_smul, b.1], fun z D e => by rw [map_smul, b.2 z D e, smul_comm]⟩,
    fun t D e => by rw [map_smul, c t D e], ?_⟩
  rw [Theory.curl, Theory.desc, Theory.desc, map_smul, map_smul, map_smul, ← d, smul_sub]

/-- **(c) Beyond the thirty steps.** -/
structure Extra (T : Theory) : Prop where
  /-- The multiplet of the supercurrent with its coefficients, for one chirality. -/
  half : HalfT T
  /-- The trace of the stress tensor is not zero. -/
  trace_ne : ∑ μ, T.Θ μ μ ≠ 0
  curl : CurrentCurl T
  rotation_trivial : RotationTrivial T
  /-- Only for two fields of dimension at most 5 (index 10). -/
  expansion : Nonempty (T.ShortDistance 10 10)
  ring : ∃ S : T.ShortDistance 6 6, T.RingRelation S
  condensate : Condensate T

end GapFromTarget
