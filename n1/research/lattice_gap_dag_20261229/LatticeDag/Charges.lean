import LatticeGap.Nodes
import GoT.Proof.PointField
import GoT.Proof.StressPairs
import GoT.Lib.Energy
import GoT.Lib.Labels
import GoT.Lib.Deriv
import Plateau
import ChargeConservation
import SpinConservation
import SpinDerive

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

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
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

/-- The charges as operators: adjoints, vacuum, action on the fields. -/
structure ChargeActionT (T : Theory) : Prop where
  star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  variation : ∀ α V (h : Test),
    T.Q α * T.field V h - T.field (T.par V) h * T.Q α = T.field (T.δ α V) h ∧
    T.Qb α * T.field V h - T.field (T.par V) h * T.Qb α = T.field (T.δb α V) h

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

/-- `f(x / r)`. -/
def dilate (r : ℝ) (f : Test) : Test :=
  if h : r = 0 then 0 else
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero h))) f

theorem dilate_apply {r : ℝ} (h : r ≠ 0) (f : Test) (x : E4) : dilate r f x = f (r⁻¹ • x) := by
  rw [dilate, dif_neg h]; rfl

/-! ## Leaves of `Supercharges` -/

variable (P : Programme)

/-- **Leaf.** `a > 0`, and the charges raise the dimension of a label by one half.
Source: [OA Schedule symmetry, Theorem 1 (dimensions), §1 Currents (`a > 0`); OA Supercharge action,
Theorem 4 (`a ≠ 0`); OA Physical charges, Theorem 1 (a)]. Owner: nobody. Closest theorem: `originalU11RawFluxFromActual851` (merged), about raw fluxes at
a cutoff and with an open hypothesis. -/
def ChargeScale : Prop := ∀ s, EnergyZero (P.limit s).T → LabelCharges (P.limit s).T

/-- **Leaf.** The supersymmetry algebra on labels. No operators occur.
Source: [OA Schedule symmetry, Theorem 2 (c), (5)], derivatives and fluxes: [OA Supercharge algebra, Theorem 4, Step 1].
Owner: nobody. Closest theorem: `GoT.Proof.LabelAlgebra` (merged), which goes the other way: from the operator
algebra and `field_injective`. The leaf `Ring.LabelAlgebra` follows from this one and `ChargeSpin` (`rot_dd`). -/
def LabelAlgebra : Prop := ∀ s, EnergyZero (P.limit s).T → LabelAlgebraT (P.limit s).T

/-- **Leaf.** The charges on labels transform as spinors under all of `SL(2) × SL(2)`.
Source: [OA Schedule symmetry, Theorem 2 (b), (c); OA Schedule operators, Theorem 3 (a)]. Owner: nobody.
Closest theorem: `GoT.Proof.RotationCovariance` (merged), which assumes `SYM`. -/
def ChargeSpin : Prop := ∀ s, EnergyZero (P.limit s).T → ChargeSpinT (P.limit s).T

/-- **Leaf.** The closed charges: `Q̄` is minus the adjoint of `Q`, both kill the vacuum, and their graded
commutator with a field is the field of the varied label.
Source: [OA Schedule operators, Theorem 4 (a), (8); OA Schedule symmetry, Theorem 2 (a), (3), Theorem 4 (a), (7)].
Owner: nobody; #1718 (merged) proves products of localized charges and assumes the action on one label.
Closest theorem: `LatticeGap.U11.charges` over `originalU11RawFluxFromActual851` (merged). It yields new operators, not
identified with `T.Q`. -/
def ChargeAction : Prop := ∀ s, EnergyZero (P.limit s).T → ChargeActionT (P.limit s).T

/-! ## Leaves of `CurrentMultiplet` -/

/-- **Leaf.** `φ, φ̄, R` are fields of dimension three with the spins `(0,0), (0,0), (½,½)`, and `Q̄ φ = 0 = Q φ̄`.
Source: [OA Supercharge algebra, Lemma 2 (13), Theorem 5; OA Schedule symmetry, Theorem 2 (b)]. Owner: nobody.
Closest theorem: `ActualRawPointMultiplet` (merged), about raw point fields at a cutoff. -/
def ChiralLabels : Prop := ∀ s, EnergyZero (P.limit s).T → ChiralLabelsT (P.limit s).T

/-- **Leaf.** `Q R ∼ J`, `Q̄ J ∼ Θ` with improvements, and the gamma traces. The sign `ς` of the note is 1 here.
Source: [OA Supercharge algebra, Theorem 2 (17)]. Owner: nobody.
Closest theorem: `stressFromCurrent.blocks` (merged). It builds a stress tensor from given currents and does not
speak about the limit. -/
def CurrentVariations : Prop := ∀ s, EnergyZero (P.limit s).T → CurrentVariationsT (P.limit s).T

/-- Both supercurrents and the stress tensor are conserved. Not a leaf: `conserved_of_leaves`. -/
def CurrentConserved : Prop := ∀ s, EnergyZero (P.limit s).T →
  (∀ α, ∑ μ, (P.limit s).T.der μ ((P.limit s).T.J μ α) = 0) ∧ (∀ α, ∑ μ, (P.limit s).T.der μ ((P.limit s).T.Jb μ α) = 0) ∧
    ∀ ν, ∑ μ, (P.limit s).T.der μ ((P.limit s).T.Θ μ ν) = 0

/-- **Leaf.** The adjoint exchanges `φ` and `φ̄` and the spin-3/2 parts of `J` and `J̄`, and `Θ` is real.
Source: [OA Stress generators, Lemma 1 (b); OA Energy bounds (21); OA Schedule operators, Theorem 2; OA Schedule sectors, after Theorem 4;
`mass_gap_20261227/gap_sector_dec27.md` §1]. Owner: nobody. Closest theorem: none about these fields. -/
def Reflection : Prop := ∀ s, EnergyZero (P.limit s).T → ReflectionT (P.limit s).T

/-! ## Leaves of `AnomalyNonzero` -/

/-- The two anomaly terms vanish together. **Proved** from other leaves: `mirrorAnomaly_of_leaves` in `Mirror.lean`.
Source: [OA Supercharge algebra, proof of Theorem 3, first step: the reflection of one axis]. -/
def MirrorAnomaly : Prop := ∀ s, EnergyZero (P.limit s).T → (
  (P.limit s).T.rb • (P.limit s).T.F = 0 ↔ (P.limit s).T.r • (P.limit s).T.Fb = 0)

/-- **Leaf.** If there were no anomaly, `⟨φ(x) φ̄(y)⟩` at distance `r` would be smaller than the free value by a
power of `r`. Smeared it is `O(r^{2+c})`; the note gets `c = 13/5`.
Source: [OA Supercharge algebra, Lemma 3 (24), Proposition 1 (27), proof of Theorem 3 (30), (31), with (19) of the
witness note]. Owner: nobody. Its conclusion contradicts `LogLower`, so with that leaf it says the same as `AnomalyNonzero`: a step of the
proof in the notes, not a weaker statement.
Closest theorem: `MultipletChart.anomaly_nonzero` (merged), which reads the conclusion off a field of a structure. -/
def PowerDecay : Prop := ∀ s, EnergyZero (P.limit s).T →
  (P.limit s).T.rb • (P.limit s).T.F = 0 → (P.limit s).T.r • (P.limit s).T.Fb = 0 →
  ∀ V Vb, (P.limit s).read V = (P.limit s).T.φ → (P.limit s).read Vb = (P.limit s).T.φb →
    ∀ f g : Test, TimeOrdered ![f, g] → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖s.S 2 ![V, Vb] ![dilate r f, dilate r g]‖ ≤ C * r ^ (2 + c)

/-- **Leaf.** The running of the coupling is seen in `⟨φ(x) φ̄(y)⟩`: smeared at distance `r` it is
`b r² / (log r)²` with `b ≠ 0`.
The coupling at a fixed physical length must be the same for all periods. The bare coupling is not: the notes have one for each period and cutoff
[OA Antiperiodic common §1 (1)]. `Trajectory` says nothing about this, and the leaf fails for a trajectory that drifts to the free theory with the period.
Source: [OA Running witness, Theorem 2, first line of (19)], for `f, g ≥ 0`. Owner: nobody.
Closest theorem: none. -/
def LogLower : Prop := ∀ s, EnergyZero (P.limit s).T → ∃ f g : Test, TimeOrdered ![f, g] ∧
  ∀ V Vb, (P.limit s).read V = (P.limit s).T.φ → (P.limit s).read Vb = (P.limit s).T.φb →
    ∃ b : ℂ, b ≠ 0 ∧ Tendsto (fun r : ℝ => ((Real.log r) ^ 2 / r ^ 2 : ℝ) * s.S 2 ![V, Vb] ![dilate r f, dilate r g])
      (𝓝[>] 0) (𝓝 b)

/-! ## Leaves of `StressTranslates` -/

/-- **Inner node, not a leaf.** `ChargeWitness.chargeWitness_of_ward` (`Witness/Root.lean`) proves it from `EuclideanWard` and the closed leaf `WardAtRealTime`.
For each size of the region there is one localized current, equal to a time profile inside a ball,
whose graded commutator with every field in a smaller diamond is the field of the varied label.
Source: [OA Schedule operators, Theorem 4 (b), (9) with (8); OA Norm charges (1)]. Owner: nobody. #1725 (merged) uses it
as a hypothesis. Closest theorem: none that gives it. The multiplet equations alone do not. -/
def ChargeWitness : Prop := ∀ s, EnergyZero (P.limit s).T → LocalStress.OneWard (P.limit s).T

/-- **Inner node, not a leaf.** A label of the mixture whose field vanishes is zero. `FieldNodes.mixtureInjective_of_leaves` proves it for the
reconstructed theories; `Root.lean` applies it. The node `FieldsInSectors` says this for
almost every sector only.
Source: [OA Schedule symmetry §1: labels are taken modulo null fields; OA Schedule sectors, Theorem 5]. Owner: nobody.
Closest theorem: none. -/
def MixtureInjective : Prop := ∀ s, EnergyZero (P.limit s).T →
  ∀ V, (∀ h : Test, HasCompactSupport h → (P.limit s).T.field V h = 0) → V = 0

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

/-- The derivative of a label is a bispinor. With this, `Ring.LabelAlgebra` follows from `LabelAlgebra` and
`ChargeSpin`. -/
theorem rot_dd (la : LabelAlgebraT T) (sp : ChargeSpinT T) (a0 : (T.a : ℂ) ≠ 0) (A B : SL2) (α α' V) :
    T.rot (A, B) (T.dd α α' V) =
      ∑ β, ∑ β', ((A⁻¹).1 α β * (B⁻¹).1 α' β') • T.dd β β' (T.rot (A, B) V) := by
  refine smul_right_injective _ a0 ?_
  change (T.a : ℂ) • T.rot (A, B) (T.dd α α' V) = (T.a : ℂ) • _
  have r : (T.a : ℂ) • ∑ β, ∑ β', ((A⁻¹).1 α β * (B⁻¹).1 α' β') • T.dd β β' (T.rot (A, B) V) =
      ∑ β, ∑ β', ((A⁻¹).1 α β * (B⁻¹).1 α' β') •
        (T.δ β (T.δb β' (T.rot (A, B) V)) + T.δb β' (T.δ β (T.rot (A, B) V))) := by
    simp only [la.mixed, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [r, ← map_smul, ← la.mixed, map_add]
  simp only [sp.spin, sp.spinb, map_sum, map_add, map_smul, Fin.sum_univ_two, smul_add]
  module

/-! ## Two decay rates -/

theorem no_log {G : ℝ → ℂ} {b : ℂ} (hb : b ≠ 0) {c C : ℝ} (hc : 0 < c)
    (d : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖G r‖ ≤ C * r ^ (2 + c))
    (l : Tendsto (fun r : ℝ => ((Real.log r) ^ 2 / r ^ 2 : ℝ) * G r) (𝓝[>] 0) (𝓝 b)) : False := by
  refine hb (tendsto_nhds_unique l (squeeze_zero_norm' (a := fun r => C * (Real.log r * r ^ (c / 2)) ^ 2) ?_ ?_))
  · filter_upwards [d, self_mem_nhdsWithin] with r h (hr : 0 < r)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    have e : (r ^ (c / 2)) ^ 2 = r ^ c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
    rw [mul_pow, e, Real.rpow_add hr, Real.rpow_two]
    field_simp
    ring
  · simpa using ((tendsto_log_mul_rpow_nhdsGT_zero (half_pos hc)).pow 2).const_mul C

section

/-! ## Operators that vanish -/

/-- A formal adjoint on smooth vectors. -/
def HasAdj (A : Module.End ℂ T.U.smooth) : Prop :=
  ∃ B : Module.End ℂ T.U.smooth, ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = ⟪(B w : T.H), (v : T.H)⟫_ℂ

theorem HasAdj.mul {A B : Module.End ℂ T.U.smooth} (ha : HasAdj A) (hb : HasAdj B) : HasAdj (A * B) := by
  obtain ⟨A', ha⟩ := ha; obtain ⟨B', hb⟩ := hb
  exact ⟨B' * A', fun v w => by rw [Module.End.mul_apply, ha, hb]; rfl⟩
theorem HasAdj.add {A B : Module.End ℂ T.U.smooth} (ha : HasAdj A) (hb : HasAdj B) : HasAdj (A + B) := by
  obtain ⟨A', ha⟩ := ha; obtain ⟨B', hb⟩ := hb
  exact ⟨A' + B', fun v w => by
    simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_right, inner_add_left, ha, hb]⟩
theorem HasAdj.smul {A : Module.End ℂ T.U.smooth} (c : ℂ) (ha : HasAdj A) : HasAdj (c • A) := by
  obtain ⟨A', ha⟩ := ha
  exact ⟨conj c • A', fun v w => by
    simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, inner_smul_left, ha, conj_conj]⟩
theorem HasAdj.sub {A B : Module.End ℂ T.U.smooth} (ha : HasAdj A) (hb : HasAdj B) : HasAdj (A - B) := by
  obtain ⟨A', ha⟩ := ha; obtain ⟨B', hb⟩ := hb
  exact ⟨A' - B', fun v w => by
    simp only [LinearMap.sub_apply, Submodule.coe_sub, inner_sub_right, inner_sub_left, ha, hb]⟩
theorem HasAdj.sum {ι : Type} (s : Finset ι) {A : ι → Module.End ℂ T.U.smooth} (h : ∀ i, HasAdj (A i)) :
    HasAdj (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun v w => by simp⟩
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- A smooth vector orthogonal to the local vectors is zero. -/
theorem ortho (hf : Fields T) (u : T.U.smooth)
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

/-- An operator with an adjoint that annihilates the vacuum and can be moved to the right through
every field is zero. -/
theorem zero_of_move (hf : Fields T) {Z : Module.End ℂ T.U.smooth} (ha : HasAdj Z) (h0 : Z T.Ω = 0)
    (mv : ∀ V (h : Test), ∃ Y : Module.End ℂ T.U.smooth, Z * T.field V h = Y * Z) : Z = 0 := by
  have loc : ∀ v ∈ T.localVectors, Z v = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => Z v = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb => by show Z (a + b) = 0; rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by show Z (c • a) = 0; rw [map_smul, ha, smul_zero]) hv
    rintro _ ⟨l, -, rfl⟩
    induction l with
    | nil => simpa using h0
    | cons p l ih =>
      obtain ⟨Y, hY⟩ := mv p.1 p.2
      have := congrArg (fun B : Module.End ℂ T.U.smooth => B ((l.map fun p => T.field p.1 p.2).prod T.Ω)) hY
      simp only [Module.End.mul_apply] at this
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, this, ih, map_zero]
  obtain ⟨B, hB⟩ := ha
  refine LinearMap.ext fun v => ortho hf _ fun w hw => ?_
  have : B w = 0 := ortho hf _ fun z hz => by
    rw [← inner_conj_symm, ← hB, loc z hz]; simp
  rw [hB, this]; simp

/-! ## Charges -/

section
variable (hf : Fields T) (sp : ChargeSpinT T) (ca : ChargeActionT T)

include ca in
theorem adj_Q (α) : HasAdj (T.Q α) := ⟨-T.Qb α, fun v w => by
  rw [LinearMap.neg_apply, Submodule.coe_neg, inner_neg_left, ← inner_conj_symm (T.Qb α w : T.H), ca.star, map_neg,
    neg_neg, inner_conj_symm]⟩
include ca in
theorem adj_Qb (α) : HasAdj (T.Qb α) := ⟨-T.Q α, fun v w => by
  rw [LinearMap.neg_apply, Submodule.coe_neg, inner_neg_left, ca.star]⟩
theorem adj_P (μ) : HasAdj (T.U.P μ) := ⟨T.U.P μ, fun v w => GoT.Energy.P_symm T.U μ v w⟩
theorem adj_lo (A : SL2) : HasAdj (GoT.lo T A) := ⟨GoT.lo T A⁻¹, fun v w => by
  have := GoT.lo_adj (T := T) A⁻¹ v w; rw [inv_inv] at this; exact this.symm⟩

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

theorem field_neg_mul (V : T.L) (h : Test) (A : Module.End ℂ T.U.smooth) :
    T.field (-V) h * A = -(T.field V h * A) := by
  ext v; simp

/-- The anticommutator of two odd operators acts on fields by that of their label maps. -/
theorem pair_move {X Y : Module.End ℂ T.U.smooth} {d e : Module.End ℂ T.L}
    (hX : ∀ V (h : Test), X * T.field V h - T.field (T.par V) h * X = T.field (d V) h)
    (hY : ∀ V (h : Test), Y * T.field V h - T.field (T.par V) h * Y = T.field (e V) h)
    (pd : ∀ V, T.par (d V) = -d (T.par V)) (pe : ∀ V, T.par (e V) = -e (T.par V)) (V) (h : Test) :
    (X * Y + Y * X) * T.field V h = T.field V h * (X * Y + Y * X) + T.field (d (e V) + e (d V)) h := by
  have x V : X * T.field V h = T.field (T.par V) h * X + T.field (d V) h := by rw [← hX V h]; abel
  have y V : Y * T.field V h = T.field (T.par V) h * Y + T.field (e V) h := by rw [← hY V h]; abel
  rw [add_mul, mul_assoc, mul_assoc, x, y, mul_add, mul_add, ← mul_assoc, ← mul_assoc, x, x, y, y,
    GoT.par_par, pd, pe]
  simp only [field_neg_mul, map_add, LinearMap.add_apply, add_mul, mul_add, mul_assoc]
  abel

include hf in
theorem gen_vacuum (e : E4) : T.U.gen e T.Ω = 0 := by
  apply Subtype.ext
  change fderiv ℝ (fun x => T.U.trans x (T.Ω : T.H)) 0 e = 0
  simp [hf.vacuum_trans]
include hf in
theorem P_vacuum (μ) : T.U.P μ T.Ω = 0 := by
  rw [PoincareRep.P, LinearMap.smul_apply, gen_vacuum hf, smul_zero]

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

include hf sp ca in
theorem charge_anti (la : ∀ α β V, T.δ α (T.δ β V) + T.δ β (T.δ α V) = 0) (α β) :
    T.Q α * T.Q β + T.Q β * T.Q α = 0 :=
  zero_of_move hf (((adj_Q ca α).mul (adj_Q ca β)).add ((adj_Q ca β).mul (adj_Q ca α)))
    (by simp [(ca.vacuum _).1]) fun V h => ⟨T.field V h, by
      rw [pair_move (fun V h => (ca.variation α V h).1) (fun V h => (ca.variation β V h).1) (par_δ sp α)
        (par_δ sp β), la, map_zero, LinearMap.zero_apply, add_zero]⟩

include hf sp ca in
theorem charge_mixed (la : ∀ α α' V, T.δ α (T.δb α' V) + T.δb α' (T.δ α V) = (T.a : ℂ) • T.dd α α' V) (α β) :
    T.Q α * T.Qb β + T.Qb β * T.Q α = -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ := by
  rw [← sub_eq_zero]
  refine zero_of_move hf ((((adj_Q ca α).mul (adj_Qb ca β)).add ((adj_Qb ca β).mul (adj_Q ca α))).sub
    ((HasAdj.sum _ fun μ => (adj_P μ).smul _).smul _))
    (by simp [(ca.vacuum _).1, (ca.vacuum _).2, P_vacuum hf]) fun V h => ⟨T.field V h, ?_⟩
  have t (μ : Fin 4) : tm μ α β = -(pauli μ α β * (if μ = 0 then -1 else I)) := by
    unfold tm; split_ifs with h
    · rw [h]; simp [pauli]
    · simp [mul_comm]
  rw [sub_mul, pair_move (fun V h => (ca.variation α V h).1) (fun V h => (ca.variation β V h).2) (par_δ sp α)
    (par_δb sp β), la, mul_sub, smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, P_field hf, dd, mul_smul_comm, Finset.mul_sum, map_smul, map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply, t, smul_add, Finset.sum_add_distrib, neg_smul, smul_smul]
  simp only [Finset.sum_neg_distrib, smul_neg, map_neg, LinearMap.neg_apply, LinearMap.sum_apply, map_sum,
    LinearMap.smul_apply, map_smul]
  module

include hf sp ca in
theorem charge_lor (hr : Relativity T) (A : SL2) (α) (v : T.U.smooth) :
    T.U.lor A (T.Q α v) =
      ∑ β, (A⁻¹).1 α β • (T.Q β ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H) := by
  obtain ⟨A', hA⟩ : ∃ A' : SL2, A'.1 = A.1.map conj := ⟨⟨A.1.map conj, by
    have := congrArg conj A.2
    rw [Matrix.det_fin_two] at this ⊢
    simpa using this⟩, rfl⟩
  have lf (V) (f : Test) : GoT.lo T A * T.field V f =
      T.field (T.rot (A, A') V) (GoT.pb A f) * GoT.lo T A := by
    ext v
    refine hr.field_lor V A A' f (GoT.pb A f) hA (fun x => ?_) v
    change f (lorentz A⁻¹ (lorentz A x)) = f x
    rw [GoT.lorentz_inv]
  have q β V (h : Test) : T.Q β * T.field V h = T.field (T.par V) h * T.Q β + T.field (T.δ β V) h := by
    rw [← (ca.variation β V h).1]; abel
  have z : GoT.lo T A * T.Q α - ∑ β, (A⁻¹).1 α β • (T.Q β * GoT.lo T A) = 0 := by
    have v0 : GoT.lo T A T.Ω = T.Ω := Subtype.ext (hr.vacuum_lor A)
    refine zero_of_move hf (((adj_lo A).mul (adj_Q ca α)).sub
      (HasAdj.sum _ fun β => ((adj_Q ca β).mul (adj_lo A)).smul _))
      (by simp [(ca.vacuum _).1, v0]) fun V h => ⟨T.field (T.par (T.rot (A, A') V)) (GoT.pb A h), ?_⟩
    rw [sub_mul, mul_assoc, q, mul_add, ← mul_assoc, lf, lf, sp.spin, ← GoT.par_rot, mul_sub, Finset.sum_mul,
      Finset.mul_sum]
    simp only [smul_mul_assoc, mul_assoc, lf, mul_smul_comm]
    simp only [← mul_assoc, q, add_mul, smul_add, Finset.sum_add_distrib, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul, smul_mul_assoc]
    abel
  have := congrArg (fun X : Module.End ℂ T.U.smooth => ((X v : T.U.smooth) : T.H)) (sub_eq_zero.mp z)
  simpa [GoT.lo] using this
end

end

/-! ## The nodes from the leaves -/

variable {P}

theorem supercharges_of_leaves (fo : P.FieldOperators) (lo : P.LorentzRestored) (sc : ChargeScale P)
    (al : LabelAlgebra P) (sp : ChargeSpin P) (ca : ChargeAction P) : P.Supercharges := fun s e =>
  have hf := (fo s).2
  ⟨sc s e,
   { charge_star := (ca s e).star
     charge_vacuum := (ca s e).vacuum
     charge_anti := charge_anti hf (sp s e) (ca s e) (al s e).anti
     charge_mixed := charge_mixed hf (sp s e) (ca s e) (al s e).mixed
     charge_lor := charge_lor hf (sp s e) (ca s e) (lo s e).2
     variation := (ca s e).variation }⟩

/-- Without an anomaly the two estimates of the scalar two-point function contradict each other. -/
theorem anomaly_terms (ti : P.Tie) (mi : MirrorAnomaly P) (pd : PowerDecay P) (ll : LogLower P) (s)
    (e : EnergyZero (P.limit s).T) :
    (P.limit s).T.rb • (P.limit s).T.F ≠ 0 ∧ (P.limit s).T.r • (P.limit s).T.Fb ≠ 0 := by
  have key : ¬((P.limit s).T.rb • (P.limit s).T.F = 0 ∧ (P.limit s).T.r • (P.limit s).T.Fb = 0) := by
    rintro ⟨h, h'⟩
    obtain ⟨V, hV⟩ := ti.onto s (P.limit s).T.φ
    obtain ⟨Vb, hVb⟩ := ti.onto s (P.limit s).T.φb
    obtain ⟨f, g, o, l⟩ := ll s e
    obtain ⟨b, hb, l⟩ := l V Vb hV hVb
    obtain ⟨c, hc, C, d⟩ := pd s e h h' V Vb hV hVb f g o
    exact no_log hb hc d l
  exact ⟨fun h => key ⟨h, (mi s e).1 h⟩, fun h => key ⟨(mi s e).2 h, h⟩⟩

theorem anomalyNonzero_of_leaves (ti : P.Tie) (mi : MirrorAnomaly P) (pd : PowerDecay P) (ll : LogLower P) :
    P.AnomalyNonzero := fun s e =>
  ⟨fun h => (anomaly_terms ti mi pd ll s e).2 (by rw [h, zero_smul]),
   fun h => (anomaly_terms ti mi pd ll s e).1 (by rw [h, zero_smul])⟩

theorem seed_of_leaves (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (inj : MixtureInjective P) (cl : ChiralLabels P) (cv : CurrentVariations P) (s)
    (e : EnergyZero (P.limit s).T) : LocalStress.Seed (P.limit s).T :=
  { field_injective := inj s e
    field_der := (fo s).2.field_der
    field_lor := (lo s e).2.field_lor
    local_even := (gl s e).local_even
    a_pos := (su s e).1.a_pos
    charge_star := (su s e).2.charge_star
    charge_mixed := (su s e).2.charge_mixed
    charge_lor := (su s e).2.charge_lor
    variation := (su s e).2.variation
    φ_scalar := (cl s e).φ_scalar
    R_vector := (cl s e).R_vector
    δR := (cv s e).δR
    δbR := (cv s e).δbR
    δbJ := (cv s e).δbJ
    δJb := (cv s e).δJb }

theorem spinData_of_leaves (su : P.Supercharges) (cv : CurrentVariations P) (s) (e : EnergyZero (P.limit s).T) :
    TraceBalance.SpinData (P.limit s).T := ⟨(su s e).2.charge_anti, (cv s e).J_trace, (cv s e).Jb_trace⟩

/-- `TraceBalance.conserved` of #1743 (merged) on the limit theories. -/
theorem conserved_of_leaves (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (inj : MixtureInjective P) (cl : ChiralLabels P) (cv : CurrentVariations P) :
    CurrentConserved P := fun s e =>
  TraceBalance.conserved (seed_of_leaves fo gl lo su inj cl cv s e)
    { der_dim := (fo s).1.der_dim
      δ_dim := (su s e).1.δ_dim
      field_bound := (fo s).2.field_bound
      field_star := (fo s).2.field_star
      field_trans := (fo s).2.field_trans
      charge_anti := (su s e).2.charge_anti
      φ_dim := (cl s e).φ_dim
      R_dim := (cl s e).R_dim
      chiral := (cl s e).chiral } (spinData_of_leaves su cv s e)

/-- The traces and the symmetry of `Θ` are `TraceBalance.derive` of #1743 (merged). -/
theorem currentMultiplet_of_leaves (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (inj : MixtureInjective P) (ti : P.Tie) (sc : ChargeScale P) (cl : ChiralLabels P)
    (cv : CurrentVariations P) (re : Reflection P)
    (mi : MirrorAnomaly P) (pd : PowerDecay P) (ll : LogLower P) : P.CurrentMultiplet := fun s e =>
  have a0 : ((P.limit s).T.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sc s e).a_pos.ne'
  have d := TraceBalance.derive (seed_of_leaves fo gl lo su inj cl cv s e) (spinData_of_leaves su cv s e)
  have cc := conserved_of_leaves fo gl lo su inj cl cv s e
  have j := J_dim (sc s e).δ_dim (cl s e).φ_dim (cl s e).R_dim (cv s e).δR (cv s e).δbR
  { φ_dim := (cl s e).φ_dim
    R_dim := (cl s e).R_dim
    J_dim := j
    Θ_dim := Θ_dim a0 (fo s).1.der_dim (sc s e).δ_dim (cl s e).R_dim (fun μ α => (j μ α).1) (cv s e).δbJ
    φ_scalar := (cl s e).φ_scalar
    R_vector := (cl s e).R_vector
    chiral := (cl s e).chiral
    φ_star := (re s e).φ_star
    J_star := (re s e).J_star
    δR := (cv s e).δR
    δbR := (cv s e).δbR
    J_trace := (cv s e).J_trace
    Jb_trace := (cv s e).Jb_trace
    δbJ := (cv s e).δbJ
    δJb := (cv s e).δJb
    trace := d.1
    trace_mirror := d.2.1
    F_ne := fun h => (anomaly_terms ti mi pd ll s e).1 (by rw [h, smul_zero])
    Fb_ne := fun h => (anomaly_terms ti mi pd ll s e).2 (by rw [h, smul_zero])
    Θ_symm := d.2.2
    Θ_conserved := cc.2.2
    Θ_star := (re s e).Θ_star }

/-- `LocalStress.stress_from_one` of #1725 (merged) on the limit theories. -/
theorem stressTranslates_of_leaves (fo : P.FieldOperators) (gl : P.GradedLocality) (lo : P.LorentzRestored)
    (su : P.Supercharges) (cm : P.CurrentMultiplet) (inj : MixtureInjective P) (w : ChargeWitness P) :
    P.StressTranslates := fun s e =>
  LocalStress.stress_from_one
    { field_injective := inj s e
      field_der := (fo s).2.field_der
      field_lor := (lo s e).2.field_lor
      local_even := (gl s e).local_even
      a_pos := (su s e).1.a_pos
      charge_star := (su s e).2.charge_star
      charge_mixed := (su s e).2.charge_mixed
      charge_lor := (su s e).2.charge_lor
      variation := (su s e).2.variation
      φ_scalar := (cm s e).φ_scalar
      R_vector := (cm s e).R_vector
      δR := (cm s e).δR
      δbR := (cm s e).δbR
      δbJ := (cm s e).δbJ
      δJb := (cm s e).δJb } (w s e)

end LatticeDag.Charges
