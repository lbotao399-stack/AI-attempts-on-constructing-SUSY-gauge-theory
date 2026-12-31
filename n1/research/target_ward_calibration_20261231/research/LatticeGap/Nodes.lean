import LatticeGap.Sectors

/-!
# The nodes

Two kinds of open statements.

* **Closed statements** speak about every theory with certain properties. They contain no lattice.
* **Statements about the construction** speak about one `Programme`: one family of lattices, one
  choice of renormalized fields and, for each subsequence along which all correlation functions
  converge, one limit theory. All nodes speak about the same objects.

`Root.lean` proves `Existence` and `Final` from them. `Uxx` is upstream's number in
`n1/research/mass_gap_h1_u1_progress_20261228/rubric.json`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory

namespace LatticeGap

/-! ## Shared data -/

/-- The renormalized fields on some of the periods and cutoffs. -/
def Renormalization.sub {tr : Trajectory} (R : Renormalization tr) (p c : ℕ → ℕ)
    (hp : StrictMono p) (hc : StrictMono c) : Renormalization (tr.sub p c hp hc) where
  ren i N := R.ren (p i) (c N)
  ren_dim i N := R.ren_dim (p i) (c N)
  ren_bound n V hV γ l ε hε := by
    obtain ⟨C, h⟩ := R.ren_bound n V hV γ l ε hε
    exact ⟨C, fun i N => h (p i) (c N)⟩

/-- Numbers for lists of labels and test functions. -/
abbrev Schwinger := ∀ k : ℕ, (Fin k → Label) → (Fin k → Test) → ℂ

/-- The iterated limit of all lattice correlation functions exists and is `S`. -/
def LimitIs {tr : Trajectory} (R : Renormalization tr) (S : Schwinger) : Prop :=
  ∃ box : ℕ → Schwinger, ∀ k V f, TimeOrdered f →
    (∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V f) atTop (𝓝 (box i k V f))) ∧
    Tendsto (fun i => box i k V f) atTop (𝓝 (S k V f))

/-- Periods and cutoffs along which everything converges, with the limit. -/
structure Selection {tr : Trajectory} (R : Renormalization tr) where
  p : ℕ → ℕ
  c : ℕ → ℕ
  hp : StrictMono p
  hc : StrictMono c
  S : Schwinger
  limit : LimitIs (R.sub p c hp hc) S

/-- A limit theory. It may have several vacua. -/
structure Mixture where
  T : Theory
  read : Label →ₗ[ℂ] T.L
  /-- The correlation functions in the tube. -/
  W : ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ

/-- Everything the nodes speak about. -/
structure Programme where
  tr : Trajectory
  R : Renormalization tr
  limit : Selection R → Mixture

/-- A family of sectors with weights. -/
structure Decomposition (T : Theory) where
  Λ : Type
  [meas : MeasurableSpace Λ]
  μ : Measure Λ
  prob : IsProbabilityMeasure μ
  F : Λ → Sector T

attribute [instance] Decomposition.meas

/-- `⟨Ω, φ_{V₁}(h₁) ⋯ φ_{Vₙ}(hₙ) Ω⟩`. -/
def vev (T : Theory) (l : List (T.L × Test)) : ℂ :=
  ⟪(T.Ω : T.H), ((l.map fun p => T.field p.1 p.2).prod T.Ω : T.H)⟫_ℂ

/-- The expectation values of the mixture are the averages of those of the sectors, and almost
every sector has the operator clauses and one vacuum. The energy bounds of the fields hold in almost
every sector with the same constants. [OA Schedule sectors, Theorem 3] -/
structure Decomposes {T : Theory} (D : Decomposition T) : Prop where
  average : ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (D.F a).theory l) D.μ ∧ ∫ a, vev (D.F a).theory l ∂D.μ = vev T l
  operators : ∀ᵐ a ∂D.μ, Operators (D.F a).theory
  unique : ∀ᵐ a ∂D.μ, VacuumUnique (D.F a).theory
  bounded : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᵐ a ∂D.μ, ∀ (h : Test) w,
    ‖((D.F a).U.energy k ((D.F a).field V h w) : (D.F a).H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((D.F a).U.energy (k + N) w : (D.F a).H)‖

/-- The localized charge of `J̄` around `J` has expectation value zero. In general the value is
`t^μ_{αα'} ∫ g` times a fixed nonzero multiple of the vacuum energy density. -/
def EnergyZero (T : Theory) : Prop :=
  ∀ (α' : Fin 2) (μ : Fin 4) (α : Fin 2) (g f : Test) (ρ τ r : ℝ), InDiamond ρ g → 2 * ρ + τ < r →
    ChargeProfile τ r f →
    ⟪(T.Ω : T.H), ((T.field (T.Jb 0 α') f * T.field (T.J μ α) g +
      T.field (T.J μ α) g * T.field (T.Jb 0 α') f) T.Ω : T.H)⟫_ℂ = 0

/-! ## Closed statements -/

/-- Bounds that do not depend on the lattice, for supports in a fixed ball at a fixed distance in
time. Small periods, and small cutoffs at each period, do not matter. -/
def Bounds {tr : Trajectory} (R : Renormalization tr) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε →
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ f : Fin k → Test,
      (∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ) →
      (∀ j j', j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), x 0 + ε ≤ y 0) →
      ‖R.corr i N V f‖ ≤ C * ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

/-- **C1.** Bounded correlation functions converge along a subsequence. A diagonal argument.
[OA Schedule limits §1] -/
def Compactness : Prop :=
  ∀ (tr : Trajectory) (R : Renormalization tr), Bounds R → Nonempty (Selection R)

/-- **C2.** A theory with several vacua is an average of theories with one vacuum.
[OA Schedule sectors, Theorems 2 and 3] -/
def Disintegration : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → LabelCharges T → Operators T →
    ∃ D : Decomposition T, Decomposes D

/-- **C3.** The short-distance expansion of the mixture holds in almost every sector, with the same
coefficients. [OA Energy norm §6; `gap_of_theory_20261227/NOTES.md` §2a] -/
def SectorExpansion : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → Operators T →
    ∀ D : Decomposition T, Decomposes D → ∀ n m (S : T.ShortDistance n m),
      ∀ᵐ a ∂D.μ, ∃ S' : (D.F a).theory.ShortDistance n m, S'.c = S.c ∧ S'.D = S.D

/-- **C4.** The correlation functions of the sectors continue to the tube, and their average at
Euclidean points is that of the mixture. [Standard; OA Schedule sectors, (4)] -/
def SectorContinuation : Prop :=
  ∀ T : Theory, LabelSpaces T → Operators T → ∀ D : Decomposition T, Decomposes D →
    ∃ G : D.Λ → ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ,
      (∀ᵐ a ∂D.μ, ∀ k V, Continues (D.F a).theory V (G a k V)) ∧
      ∀ k (V : Fin k → T.L) W, Continues T V W → ∀ f : Fin k → Test, TimeOrdered f →
        Integrable (fun a => ∫ x : Fin k → E4, G a k V (euclid x) * ∏ j, f j (x j)) D.μ ∧
        ∫ a, (∫ x : Fin k → E4, G a k V (euclid x) * ∏ j, f j (x j)) ∂D.μ =
          ∫ x : Fin k → E4, W (euclid x) * ∏ j, f j (x j)

/-- **C5.** In one vacuum the square of the condensate is the number `ξ` of the ring relation.
Proved in `LatticeGap/ValueSquared.lean`.
[OA Schedule sectors, Theorem 4 (b); MG Separated descent §2, after (5)] -/
def ValueSquared : Prop :=
  ∀ T : Theory, LabelClauses T → Operators T → VacuumUnique T →
    ∀ (S : T.ShortDistance 6 6) (ξ : ℂ), RingAt T S ξ → ξ ≠ 0 → Condensate T

/-! ## Statements about the construction -/

namespace Programme

variable (P : Programme)

/-- **U02.** The vacuum integral of each finite lattice is not zero. -/
def VacuumNonzero : Prop :=
  ∀ i N, XuGap.ActualFiniteSU2OverlapU01.denominator (n := P.tr.size i N) (P.tr.β i N) (P.tr.m i N) ≠ 0

/-- **U03 and U04.** Uniform bounds on all correlation functions. [OA Schedule limits §2, §5] -/
def UniformBounds : Prop := Bounds P.R

/-- **U05, tie.** Each limit is a theory: its Euclidean correlation functions are the lattice
limits, its fields are the labels. [OA Schedule operators, Theorems 1-3] -/
structure Tie : Prop where
  euclidean : ∀ (s : Selection P.R) (k : ℕ) (V : Fin (k + 1) → Label) (f : Fin (k + 1) → Test),
    TimeOrdered f →
      s.S _ V f = ∫ x : Fin (k + 1) → E4, (P.limit s).W _ V (euclid x) * ∏ j, f j (x j)
  continues : ∀ (s : Selection P.R) (k : ℕ) (V : Fin k → Label),
    Continues (P.limit s).T (fun j => (P.limit s).read (V j)) ((P.limit s).W k V)
  onto : ∀ s, Function.Surjective (P.limit s).read
  dim : ∀ s n, (P.limit s).T.dim n = (Label.dim n).map (P.limit s).read

/-- **U05, null fields.** No more labels are lost than in the free theory.
[OA Schedule field equations, Theorem 1] -/
def NullFields : Prop :=
  ∀ s n, Module.finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim n) ≤
    Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)

/-- **U06, fields.** [OA Schedule operators, Theorems 1 and 2, 3 (c)] -/
def FieldOperators : Prop := ∀ s, LabelSpaces (P.limit s).T ∧ Fields (P.limit s).T

/-- **U10, "zero energy".** The vacuum energy is zero. The notes get this only by a choice of the
coupling and of the periods, so a trajectory given in advance may fail here.
[OA Vacuum energy zero, Theorem 1 (25); OA Schedule symmetry, Proposition 1] -/
def VacuumEnergyZero : Prop := ∀ s, EnergyZero (P.limit s).T

/-- **U06, locality.** [OA Schedule operators, Theorem 3 (b)] -/
def GradedLocality : Prop := ∀ s, EnergyZero (P.limit s).T → Locality (P.limit s).T

/-- **No number upstream.** Rotations are restored, the energy is in the forward cone and the
Lorentz group acts. [OA Schedule symmetry, Theorem 2 (b); OA Schedule operators, Theorem 3 (a)] -/
def LorentzRestored : Prop :=
  ∀ s, EnergyZero (P.limit s).T → LabelRotations (P.limit s).T ∧ Relativity (P.limit s).T

/-- **U11.** [OA Schedule operators, Theorem 4; OA Schedule symmetry, Theorems 2 and 4] -/
def Supercharges : Prop :=
  ∀ s, EnergyZero (P.limit s).T → LabelCharges (P.limit s).T ∧ Charges (P.limit s).T

/-- **U12, U13.** The multiplet of currents and its anomalies. [OA Supercharge algebra (5)-(18)] -/
def CurrentMultiplet : Prop := ∀ s, EnergyZero (P.limit s).T → Multiplet (P.limit s).T

/-- **U12.** The anomaly coefficients are not zero. [OA Supercharge algebra, Theorem 3] -/
def AnomalyNonzero : Prop := ∀ s, EnergyZero (P.limit s).T → Anomaly (P.limit s).T

/-- **U13, stress.** [MG Sector §2; OA Stress, Theorem 1] -/
def StressTranslates : Prop := ∀ s, EnergyZero (P.limit s).T → StressCharge (P.limit s).T

/-- **U13, curl.** [OA Curl identity, Theorem 1 (c)] -/
def Curl : Prop := ∀ s, EnergyZero (P.limit s).T → CurlExact (P.limit s).T

/-- **No number upstream.** [OA Chiral ring relation, Theorem 1 (a)] -/
def RotationsOnCohomology : Prop := ∀ s, EnergyZero (P.limit s).T → RotationTrivial (P.limit s).T

/-- **U13, expansion.** [OA `overlap_schedule_expansion_dec27.md` and
`overlap_schedule_expansion_operators_dec27.md` ("Energy norm"), Theorem 2] -/
def Expansion : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n m, Nonempty ((P.limit s).T.ShortDistance n m)

/-- **U13, ring.** [OA Chiral ring relation, Theorem 2] -/
def Ring : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∃ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), RingAt (P.limit s).T S ξ

/-- **U17.** The number in the ring relation is not zero. `Xi/Nodes.lean` splits this node.
[MG Nonvanishing (1); OA Gap application §1 (2): the choice for zero vacuum energy also serves here] -/
def XiNonzero : Prop :=
  ∀ s, EnergyZero (P.limit s).T →
    ∀ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), RingAt (P.limit s).T S ξ → ξ ≠ 0

/-- **U10, all fields in each sector.** [OA Schedule sectors, Theorem 5; `NoNumber` is not stated
in that note] -/
def FieldsInSectors : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D →
    ∀ᵐ a ∂D.μ, NoNumber (D.F a).theory ∧ FieldInjective (D.F a).theory

end Programme

end LatticeGap
