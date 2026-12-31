import LatticeGap.Limit

/-!
# One set of labels, many vacua

The lattice limit is a mixture `T` of vacua. A vacuum sector keeps the labels of `T` and everything
that is said about labels alone. It has its own Hilbert space, vacuum, fields and charges. So the
clauses of `SYM` split into two groups. `LabelClauses` pass from the mixture to each sector because
they are the same statements. `OperatorClauses` do not.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory

namespace LatticeGap

/-- No field except zero is a number times the identity. (Verbatim from `LatticeGap.Final`.) -/
def NoNumber (T : Theory) : Prop :=
  ∀ (V : T.L) (c : ℂ), (∀ (h : Test) v, T.field V h v = (c * ∫ x, h x) • v) → V = 0

/-- Four supercharges with the algebra `{Q, Q*} = a (H + P·σ)`. (Verbatim from `LatticeGap.Final`.) -/
structure Charges (T : Theory) : Prop where
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ
  charge_lor : ∀ (A : SL2) α (v : T.U.smooth),
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)
  variation : ∀ α V (h : Test),
    T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h

/-- The gluino mass is exactly zero on every lattice. (Verbatim from `LatticeGap.Final`.) -/
def Trajectory.Massless (tr : Trajectory) : Prop := ∀ i N, tr.m i N = 0

/-- One trajectory for each value `x` of the inverse coupling at a fixed length. (Verbatim from `LatticeGap.Final`.) -/
structure CouplingFamily where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  tr : ℝ → Trajectory
  a_common : ∀ x y, (tr x).a = (tr y).a
  side_common : ∀ x y, (tr x).side = (tr y).side
  rate : ∃ c > 0, ∃ C, ∀ i N, ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, x ≤ y →
    c * (y - x) ≤ (tr y).β i N - (tr x).β i N ∧ (tr y).β i N - (tr x).β i N ≤ C * (y - x)

/-- Keep some of the periods and some of the cutoffs. (Verbatim from `LatticeGap.Final`.) -/
def Trajectory.sub (tr : Trajectory) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
    Trajectory where
  a N := tr.a (c N)
  a_pos _ := tr.a_pos _
  a_lim := tr.a_lim.comp hc.tendsto_atTop
  side i := tr.side (p i)
  side_lim := tr.side_lim.comp hp.tendsto_atTop
  lattice i N := tr.lattice (p i) (c N)
  lattice_side _ _ := tr.lattice_side _ _
  β i N := tr.β (p i) (c N)
  β_nonneg _ _ := tr.β_nonneg _ _
  β_run i := (tr.β_run (p i)).comp hc.tendsto_atTop
  m i N := tr.m (p i) (c N)
  m_nonneg _ _ := tr.m_nonneg _ _
  m_lim i K := (tr.m_lim (p i) K).comp hc.tendsto_atTop

/-- What depends on the vacuum. -/
structure Sector (T : Theory) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  U : PoincareRep H
  Ω : U.smooth
  field : T.L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth
  Q : Fin 2 → Module.End ℂ U.smooth
  Qb : Fin 2 → Module.End ℂ U.smooth

attribute [instance] Sector.normed Sector.inner Sector.complete

/-- The theory of one sector, with the labels of the mixture. -/
@[reducible] def Sector.theory {T : Theory} (F : Sector T) : Theory :=
  { T with
    H := F.H
    normed := F.normed
    inner := F.inner
    complete := F.complete
    U := F.U
    Ω := F.Ω
    field := F.field
    Q := F.Q
    Qb := F.Qb }

/-- Spaces of labels and their dimensions. -/
structure LabelSpaces (T : Theory) : Prop where
  dim_mono : Monotone T.dim
  dim_finite : ∀ n, FiniteDimensional ℂ (T.dim n)
  dim_top : ∀ V, ∃ n, V ∈ T.dim n
  der_dim : ∀ μ n, ∀ V ∈ T.dim n, T.der μ V ∈ T.dim (n + 2)
  star_dim : ∀ n, ∀ V ∈ T.dim n, T.star V ∈ T.dim n

/-- Rotations of labels. -/
structure LabelRotations (T : Theory) : Prop where
  rot_dim : ∀ g n, ∀ V ∈ T.dim n, T.rot g V ∈ T.dim n
  rot_poly : ∀ (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (T.rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

/-- The multiplet of the stress tensor with its anomalies, as equations between labels. -/
structure Multiplet (T : Theory) : Prop where
  φ_dim : T.φ ∈ T.dim 6 ∧ T.φb ∈ T.dim 6
  R_dim : ∀ μ, T.R μ ∈ T.dim 6
  J_dim : ∀ μ α, T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7
  Θ_dim : ∀ μ ν, T.Θ μ ν ∈ T.dim 8
  φ_scalar : ∀ g, T.rot g T.φ = T.φ ∧ T.rot g T.φb = T.φb
  R_vector : ∀ A B α β, T.rot (A, B) (T.bi T.R α β) =
    ∑ α', ∑ β', ((A⁻¹).1 α α' * (B⁻¹).1 β β') • T.bi T.R α' β'
  chiral : ∀ α, T.δb α T.φ = 0 ∧ T.δ α T.φb = 0
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb
  J_star : ∃ c : ℂ, ∀ α β γ,
    T.star (T.bi (fun μ => T.Jb μ γ) β α + T.bi (fun μ => T.Jb μ α) β γ) =
      c • (T.bi (fun μ => T.J μ γ) α β + T.bi (fun μ => T.J μ α) γ β)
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
  trace : ∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = -(T.rb / T.a) • T.F
  trace_mirror : ∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = -(T.r / T.a) • T.Fb
  F_ne : T.F ≠ 0
  Fb_ne : T.Fb ≠ 0
  Θ_symm : ∀ μ ν, T.Θ μ ν = T.Θ ν μ
  Θ_conserved : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0
  Θ_star : ∀ μ ν, T.star (T.Θ μ ν) = (if μ = 0 ↔ ν = 0 then 1 else -1 : ℂ) • T.Θ μ ν

/-- The anomaly does not vanish. -/
structure Anomaly (T : Theory) : Prop where
  r_ne : T.r ≠ 0
  rb_ne : T.rb ≠ 0

/-- The curl identity. -/
def CurlExact (T : Theory) : Prop :=
  ∃ B ∈ T.dim 8, T.LeftScalar 4 B ∧
    (∀ (t : ℂ) (D : SL2), D.1 = !![1, t; 0, 1] → T.rot (1, D) B = B) ∧ T.curl = T.δb 0 B

/-- Undotted rotations act trivially on the cohomology of `Q̄_-`. -/
def RotationTrivial (T : Theory) : Prop :=
  ∀ n, ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → ∀ A, ∃ W ∈ T.dim n, T.rot (A, 1) V - V = T.δb 0 W

/-- Fields as operators, without locality and without the Lorentz group. -/
structure Fields (T : Theory) : Prop where
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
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
  cyclic : ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v - w) : T.H)‖ < s

/-- Graded locality. -/
structure Locality (T : Theory) : Prop where
  local_even : ∀ V W, T.par V = V → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = T.field W g * T.field V f
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)

/-- The forward cone and the Lorentz group. -/
structure Relativity (T : Theory) : Prop where
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_lor : ∀ A, T.U.lor A T.Ω = T.Ω
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)

/-- The localized energy and momentum translate every local field. -/
def StressCharge (T : Theory) : Prop :=
  ∀ ν V (h f : Test) (ρ τ r : ℝ), InDiamond ρ h → 2 * ρ + τ < r → ChargeProfile τ r f →
    T.field (T.momentumDensity ν) f * T.field V h - T.field V h * T.field (T.momentumDensity ν) f =
      T.U.P ν * T.field V h - T.field V h * T.U.P ν

/-- The charges on labels: normalization and dimensions. -/
structure LabelCharges (T : Theory) : Prop where
  a_pos : 0 < T.a
  δ_dim : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1)

/-- All operator clauses that hold in the mixture and in each sector. -/
structure Operators (T : Theory) : Prop where
  fields : Fields T
  locality : Locality T
  relativity : Relativity T
  charges : Charges T
  stress : StressCharge T

/-- All clauses about labels. -/
structure LabelClauses (T : Theory) : Prop where
  spaces : LabelSpaces T
  rotations : LabelRotations T
  charges : LabelCharges T
  multiplet : Multiplet T
  anomaly : Anomaly T
  curl : CurlExact T
  rotation_trivial : RotationTrivial T

/-- Statements about labels are the same in each sector. -/
theorem LabelClauses.sector {T : Theory} (h : LabelClauses T) (F : Sector T) :
    LabelClauses F.theory where
  spaces := { h.spaces with }
  rotations := { h.rotations with }
  charges := { h.charges with }
  multiplet := { h.multiplet with }
  anomaly := { h.anomaly with }
  curl := h.curl
  rotation_trivial := h.rotation_trivial

/-- One vacuum. False in the mixture. -/
def VacuumUnique (T : Theory) : Prop :=
  ∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}

/-- The ring relation with its number `ξ` shown. -/
def RingAt (T : Theory) (S : T.ShortDistance 6 6) (ξ : ℂ) : Prop :=
  ∃ (Y E : ℝ → T.L) (δ : ℝ) (K : ℕ), 0 < δ ∧
    (∀ s, Y s ∈ T.dim 11 ∧ T.LeftScalar 1 (Y s)) ∧
    (∀ s, 0 < s → S.D (pair s) (-pair s) T.φ T.φ - T.δb 0 (Y s) - E s ∈ T.nonscalar) ∧
    (∀ s, 0 < s → ∀ g, T.rot g (T.δb 0 (Y s) + E s) = T.δb 0 (Y s) + E s) ∧
    (∃ C, ∀ s, 0 < s → s ≤ 1 → ‖S.c (pair s) (-pair s) T.φ T.φ - ξ‖ ≤ C * s ^ δ) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ C, ∀ s, 0 < s → s ≤ 1 →
      ‖ℓ (E s)‖ ≤ C * s ^ δ ∧ ‖ℓ (Y s)‖ ≤ C / s ^ K

theorem RingAt.relation {T : Theory} {S : T.ShortDistance 6 6} {ξ : ℂ} (h : RingAt T S ξ) :
    T.RingRelation S := by
  obtain ⟨Y, E, δ, K, h⟩ := h
  exact ⟨ξ, Y, E, δ, K, h⟩

/-- The relation only uses the coefficients, so it holds in a sector with the same coefficients. -/
theorem RingAt.sector {T : Theory} {S : T.ShortDistance 6 6} {ξ : ℂ} (h : RingAt T S ξ)
    (F : Sector T) (S' : F.theory.ShortDistance 6 6) (hc : S'.c = S.c) (hD : S'.D = S.D) :
    RingAt F.theory S' ξ := by
  obtain ⟨Y, E, δ, K, h⟩ := h
  refine ⟨Y, E, δ, K, ?_⟩
  rw [hc, hD]
  exact h

/-- The value of the gluino bilinear in one vacuum. -/
def Condensate (T : Theory) : Prop :=
  ∃ v : ℂ, v ≠ 0 ∧ ∀ h : Test, ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x

/-- A field that acts as zero is zero. -/
def FieldInjective (T : Theory) : Prop :=
  ∀ V, (∀ h : Test, HasCompactSupport h → T.field V h = 0) → V = 0

end LatticeGap
