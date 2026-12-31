import TargetReconstruction.Statements.PointsFromWords
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The vacuum energy from the partition functions: statement (Step 30 (a), the clause `UpperFluxLaws.vacuum`)

`WordInputs` asks that the vacuum energy density is not positive. No step of the paper gives this for a single sequence of lattices. The note `overlap_vacuum_energy_zero_dec26.md` proves it for almost every value of the coupling in an interval,
along periods that are chosen with the coupling, by a comparison of two partition functions. In `Z_A` the gluino is antiperiodic on all axes and the gauge field is periodic. In `Z_P` the gluino is periodic on all axes, and
the gauge field is periodic up to two constant rotations that anticommute in SU(2): one unit of magnetic flux, in the plane 12. Here the clause is replaced by

* `Model`, `Good`: two families of functions of a complex coupling `δ`, for each period `i` and cutoff `N`, and their estimates. These are the texts of `LatticeDag/Energy/Family.lean` (Lean 4.19, on main), unchanged. Each estimate is about finite lattices, or
  about the limit of the cutoff at one fixed period, except for `sign`, which is about large periods;
* `Tie`: for almost every `δ` the other data of `WordInputs` exist along the chosen periods, and their vacuum energy is a positive multiple of the limit of the energies of the model.

**It is an exchange, not less physics, and no step is finished.** Neither `Good` nor `Tie` is proved for any lattice.

**Strength.** As statements of existence, `EnergyInputs` and `WordInputs` are equivalent (given the closed statement `Energy.Selection`), because a model with constant partition functions satisfies the text; this is proved in `EnergyCheck.lean`.
The use of the text is the model of the notes: it says what has to be proved for the partition functions of the lattice.

| clause of `Good` | place in the note |
|---|---|
| `size` | First boxes (1); Lemma 1 (b) for `Z_P` |
| `point` | Division periods (3) |
| `real` | §1: both partition functions are real and `Z_P ≥ 0`. It also asks `0 < Z_A` on each finite lattice; in Lean 4.19 this is `XuGap.actualU2_original_denominator_positive` |
| `ratio` | definition of `q` |
| `twist` | Lemma 2 |
| `small` | Lemma 3 |
| `coupling`, `rate` | Occupied trajectory (4)-(6) |
| `volume`, `same`, `shift` | (15), (16) |
| `growth` | Lemma 6 (b) |
| `sign` | Lemma 7, with Theorem 2 of the sign note |

**The order of the choices** (Schedule symmetry, §6): the cutoffs `c`, then the periods `q` with energies that tend to zero for almost every `δ`, then `δ` outside a null set that depends on `c` and `q`, then a subsequence `s` with bounded deficits, which depends on
`δ`, then all other data, which take further subsequences. So `Tie` asks nothing for periods whose deficits are not bounded: the notes have no limit there. **`Tie` speaks of every `s` with bounded deficits.** The notes say "a subsequence with bounded deficits";
that any such subsequence will do is our reading, since the notes use only the bound.

**Why `sign` is an input.** For the data of one `Tie` the energy is not negative, by positivity (`EnergyCheck.lean`). But Lemma 7 takes couplings and cutoffs that vary with the period, and `Tie` has one coupling; so `sign` does not follow from it.

**What the tie asks from the lattice.** `en` is the derivative of `log (Z_P / Z_A)` in the bare coupling, per volume. That it converges to a positive multiple of the energy in the algebra of the currents is the trace identity, (9) and (13) of the note.

**No circle.** `growth` and `sign` do not use that the energy is zero. A proof of `Tie` must not use it either, nor what `WordInputs` forbids for its own clauses.

The model does not say that its functions are the partition functions of the lattice of `Paper.Target`; that lattice occurs in `LatticeCore.limit` only.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

/-! ## The model (from `LatticeDag/Energy/Family.lean`) -/

namespace Energy

/-- Functions of a complex coupling, for each period and cutoff, and the ratio `q` as a function of the bare coupling. -/
structure Model where
  (R lo hi C₁ : ℝ)
  (k K : ℕ)
  /-- The volume. -/
  V : ℕ → ℝ
  /-- `Z_A` and `Z_P` with a common scalar factor. -/
  F : ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℂ → ℂ
  /-- The bare coupling. -/
  b : ℕ → ℕ → ℂ → ℂ
  /-- `Z_P / Z_A` as a function of the bare coupling. -/
  q : ℕ → ℕ → ℝ → ℝ

namespace Model
variable (X : Model)

def rat (i N : ℕ) (δ : ℝ) : ℝ := X.q i N (X.b i N δ).re
def en (i N : ℕ) (δ : ℝ) : ℝ := -(3 / (4 * Real.pi ^ 2)) * logDeriv (X.q i N) (X.b i N δ).re / X.V i

/-- The limits at one coupling `δ` and one period `i` along the cutoffs `c`: the deficit `H`, the ratio `r` and the energy `e`. -/
structure At (δ : ℝ) (i : ℕ) (c : ℕ → ℕ) (H r e : ℝ) : Prop where
  pos : 0 < r
  vacuum : Tendsto (fun j => (X.F i (c j) δ).re) atTop (𝓝 (Real.exp (-(X.V i * H))))
  ratio : Tendsto (fun j => X.rat i (c j) δ) atTop (𝓝 r)
  energy : Tendsto (fun j => X.en i (c j) δ) atTop (𝓝 e)

/-- The estimates, uniform in period and cutoff. -/
structure Good : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  lt : X.lo + X.C₁ < X.hi
  V : ∀ i, 0 < X.V i
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  point : ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖X.F i N y‖
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  small : ∃ A : ℝ, ∀ i < X.k, ∀ N, ∀ δ ∈ Icc X.lo X.hi, Real.exp (-A) ≤ (X.FP i N δ).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (X.b i N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖deriv (X.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re
  volume : ∃ Q > 1, ∀ i, X.V (i + X.k) = Q * X.V i
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  growth : ∀ η > 0, ∃ C : ℝ, ∀ i, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → |e| ≤ C * Real.exp (η * H)
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

end Model

/-- **Closed: no lattice and no field.** One sequence `c` of cutoffs and one sequence `q` of periods, such that for almost every `δ` the limits exist, the energies tend to zero, and the deficits are bounded along a subsequence `s`.
The proof is `Energy.selection` in `Energy.lean`. -/
def Selection : Prop :=
  ∀ X : Model, X.Good → ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r e : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi),
    (∀ i, X.At δ i c (H i δ) (r i δ) (e i δ)) ∧ Tendsto (fun n => e (q n) δ) atTop (𝓝 0) ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (q (s n)) δ ≤ B

end Energy

/-! ## The other data -/

/-- The fields of `WordInputs` that concern the algebra of the currents: without the lattice of the target, without `interaction`, and with the first clause of `UpperFluxLaws` only. -/
structure CurrentCore where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  W : Word V → ℂ
  p : ℕ → ℝ
  C : ℕ → Word V → ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  periodic : PeriodicLaws o p C
  words : WordLaws W C
  variation : VariationLaws o (pointsOf W) j d δ z y R n
  labels : TargetLabels o o' j
  laws : LabelLaws (pointsOf W) j d δ (fun α => o.adjointVariation (δ α)) z y w
  /-- As `UpperFluxLaws.flux`. -/
  flux : ∀ α k (u : Fin k → V) x, Function.Injective x → ∀ i,
    Tendsto (fun r => boxFlux (pointsOf W) (fun μ => j (current z y μ (Fin.castAdd 2 α))) (x i) r x u) (𝓝[>] 0)
      (𝓝 (pointsOf W k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n))
attribute [instance] CurrentCore.group CurrentCore.module

/-- The sum in `UpperFluxLaws.vacuum`: four times the vacuum energy density. -/
def CurrentCore.energy (D : CurrentCore) : ℝ :=
  ∑ α, (pointsOf D.W 1 0 (fun _ => D.δ α (D.o.star (D.j (current D.z D.y 3 (Fin.castAdd 2 α)))))).re

/-- **All data of `WordInputs` without the clause `vacuum`.** -/
structure LatticeCore extends CurrentCore where
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit (pointsOf W) j c N a β Z
  interaction : ShortDistance o (pointsOf W) j

/-- With the missing inequality these are the inputs. -/
def LatticeCore.toWordInputs (D : LatticeCore) (h : D.energy ≤ 0) : WordInputs where
  V := D.V
  o := D.o
  o' := D.o'
  j := D.j
  d := D.d
  δ := D.δ
  z := D.z
  y := D.y
  w := D.w
  W := D.W
  c := D.c
  N := D.N
  a := D.a
  β := D.β
  Z := D.Z
  p := D.p
  C := D.C
  R := D.R
  n := D.n
  countable := D.countable
  limit := D.limit
  periodic := D.periodic
  words := D.words
  variation := D.variation
  labels := D.labels
  laws := D.laws
  flux := ⟨D.flux, h⟩
  interaction := D.interaction

/-- **The tie.** `q ∘ s` are periods with bounded deficits. Along a subsequence `t` of them, and further cutoffs, all data exist, and their vacuum energy is a positive multiple of the limit of the energies of the model (Schedule symmetry, Proposition 1, with the
construction it cites; Vacuum energy (13) and Theorem 1). The null set may depend on the cutoffs `c` and on `q`, not on `s`. -/
def Energy.Model.Tie (X : Energy.Model) : Prop :=
  ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∀ᵐ δ : ℝ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r e : ℕ → ℝ) (B : ℝ),
    (∀ n, X.At δ (q (s n)) c (H n) (r n) (e n)) → (∀ n, H n ≤ B) →
      ∃ (D : LatticeCore) (a : ℝ) (t : ℕ → ℕ), 0 < a ∧ StrictMono t ∧ Tendsto (fun n => e (t n)) atTop (𝓝 (a * D.energy))

/-- **Inputs with the partition functions.** -/
structure EnergyInputs where
  X : Energy.Model
  good : X.Good
  tie : X.Tie

/-- **The root with the partition functions.** -/
def RootFromEnergy : Prop := Nonempty EnergyInputs → Paper.SuperYangMills

/-! ## The composition -/

theorem wordInputs_of_energy (h : Energy.Selection) (I : EnergyInputs) : Nonempty WordInputs := by
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := h I.X I.good
  have pos : volume (Icc (I.X.lo + I.X.C₁) I.X.hi) ≠ 0 := by simp [Real.volume_Icc, I.good.lt]
  haveI : NeBot (ae (volume.restrict (Icc (I.X.lo + I.X.C₁) I.X.hi))) := ae_neBot.2 fun h => pos (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.tie c q hc hq)).exists
  obtain ⟨D, a, t, ha, ht, hD⟩ := hT s hs (fun n => H (q (s n)) δ) (fun n => r (q (s n)) δ) (fun n => e (q (s n)) δ) B (fun n => hA _) hB
  have zero := tendsto_nhds_unique hD (he.comp (hs.comp ht).tendsto_atTop)
  exact ⟨D.toWordInputs ((mul_eq_zero.1 zero).resolve_left ha.ne').le⟩

theorem rootFromEnergy_of (h : Energy.Selection) (r : RootFromWords) : RootFromEnergy := fun ⟨I⟩ => r (wordInputs_of_energy h I)

end
end TargetReconstruction
