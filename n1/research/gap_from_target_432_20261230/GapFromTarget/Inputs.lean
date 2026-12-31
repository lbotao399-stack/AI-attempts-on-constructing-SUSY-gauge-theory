import GapFromTarget.Lists
import TargetReconstruction.Statements.Root

/-!
# One family of sectors for `Paper.SuperYangMills` and the mass gap: the inputs

`GapInputs` contains `TargetReconstruction.Inputs`, whose fields give `Paper.SuperYangMills` (`TargetReconstruction.Root`), and adds what the mass
gap needs. `GapRoot` says that the same family of sectors then has a mass gap in almost every sector. This file has definitions only. No field is proved in Lean.

Each field names its source: a step of `paper/main.tex` (#1639) or a leaf of #1686. *paper*: there is an argument on paper. *open*: there is none that is complete;
on #1686 the leaf is open.

**Frame.** The gap theorem uses other conventions than the target: index `0` is the time, and space is reversed. `Frame F K` says that `K` is the theory
`F` in these conventions, with labels modulo the fields that are zero in this sector. So the clauses of the gap theorem are used here with
their own text (`GapFromTarget.Lists`, `LatticeDag.Split.Charges.Half`).
-/

noncomputable section
open Complex MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field QuantumTheory IsChargeSequence lorentzForm)
open TargetReconstruction (Ops Points IsNull Wightman Regular Continues Decomposes Charges unit current)
open scoped Topology InnerProductSpace SchwartzMap

namespace GapFromTarget

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The point of the target with the coordinates `x` of the gap theorem: `x 0` is the time, and space is reversed. -/
def point (x : E4) : Space := WithLp.toLp 2 ![-x 1, -x 2, -x 3, x 0]

/-- The index of the target. -/
def index : Fin 4 → Fin 4 := ![3, 0, 1, 2]

/-- Labels that the target does not name, in the frame of the gap theorem (index `0` is the time). -/
structure Names (V : Type) [AddCommGroup V] [Module ℂ V] where
  /-- Labels of dimension at most `n/2`. -/
  dim : ℕ → Submodule ℂ V
  /-- The axial current. -/
  R : Fin 4 → V
  /-- The supercurrent, as a member of the multiplet. -/
  J : Fin 4 → Fin 2 → V
  /-- The Euclidean stress tensor. -/
  Θ : Fin 4 → Fin 4 → V
  /-- The coefficient of the anomaly. -/
  r : ℂ

/-- **`K` is the theory `F` in the frame of the gap theorem.** `i` identifies the Hilbert spaces and `q` the labels. The charges `K.Q`, `K.Qb` and the number `K.rb` are not
mentioned; no clause below depends on them. -/
structure Frame (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V)
    (F : TargetReconstruction.Theory V) (K : GoT.Theory) where
  i : F.H ≃ₗᵢ[ℂ] K.H
  q : V →ₗ[ℂ] K.L
  surjective : Function.Surjective q
  kernel : ∀ v, q v = 0 ↔ ∀ f, F.field v f = 0
  vacuum : (K.Ω : K.H) = i F.vacuum
  trans : ∀ x ψ, K.U.trans x (i ψ) = i (F.poincare (point x) 1 ψ)
  lor : ∀ A ψ, K.U.lor A (i ψ) = i (F.poincare 0 A ψ)
  field : ∀ v (f : TargetReconstruction.Test) (h : GoT.Test), (∀ x, h x = f (point x)) → ∀ (ψ : F.domain) (χ : K.U.smooth), (χ : K.H) = i ψ →
    (K.field (q v) h χ : K.H) = i (F.field v f ψ)
  dim : ∀ n, K.dim n = (N.dim n).map q
  star : ∀ v, K.star (q v) = q (o.star v)
  rot : ∀ g v, K.rot g (q v) = q (o.rot g v)
  der : ∀ μ v, K.der μ (q v) = -q (d (index μ) v)
  variation : ∀ α v, K.δ α (q v) = q (δ α v)
  variation_star : ∀ α v, K.δb α (q v) = -q (δstar α v)
  a : K.a = 2
  r : K.r = N.r
  φ : K.φ = q (j (unit (.bilinear true)))
  φb : K.φb = q (j (unit (.bilinear false)))
  R : ∀ μ, K.R μ = q (N.R μ)
  J : ∀ μ α, K.J μ α = q (N.J μ α)
  /-- `J̄` is defined by the adjoint of `J`. -/
  Jb : ∀ μ α, K.Jb μ α = -(sg μ • q (o.star (N.J μ α)))
  Θ : ∀ μ ν, K.Θ μ ν = q (N.Θ μ ν)

/-- `p` holds in almost every vacuum sector. As in `TargetReconstruction.Inputs.charges`: `T` is a theory that `Reconstruction` gives for `G`, and `F` are its sectors. -/
def InSectors (o : Ops V) (G : Points V) (p : TargetReconstruction.Theory V → Prop) : Prop :=
  ∀ (T : TargetReconstruction.Theory V) (hT : Wightman o T), Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → TargetReconstruction.Theory V), Decomposes o T hT P F → ∀ᵐ s ∂P, p (F s)

/-- **Dimensions of labels** (Step 14; the variations: Step 27, *paper*). -/
structure Graded (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (N : Names V) : Prop where
  mono : Monotone N.dim
  finite : ∀ n, FiniteDimensional ℂ (N.dim n)
  top : ∀ v, ∃ n, v ∈ N.dim n
  star : ∀ n, ∀ v ∈ N.dim n, o.star v ∈ N.dim n
  rot : ∀ g n, ∀ v ∈ N.dim n, o.rot g v ∈ N.dim n
  der : ∀ μ n, ∀ v ∈ N.dim n, d μ v ∈ N.dim (n + 2)
  variation : ∀ α n, ∀ v ∈ N.dim n, δ α v ∈ N.dim (n + 1) ∧ δstar α v ∈ N.dim (n + 1)
  bilinear : ∀ u, j (unit (.bilinear u)) ∈ N.dim 6
  axial : ∀ μ, N.R μ ∈ N.dim 6

/-- **The names are those of the target** (Steps 23 and 26, *paper*). As in `LabelLaws`, all equations are for Euclidean correlations at different points. -/
structure Named (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V) (z y : ℂ) : Prop where
  /-- The time component of `J` is the current whose integral is the charge `Q`. The other components are not compared. -/
  current : ∀ α, IsNull G (N.J 0 α - j (current z y 3 (Fin.castAdd 2 α)))
  /-- The axial current and the stress tensor are real. `sg` is the sign of the reflection of the time axis. -/
  axial_real : ∀ μ, IsNull G (o.star (N.R μ) - sg μ • N.R μ)
  stress_real : ∀ μ ν, IsNull G (o.star (N.Θ μ ν) - (sg μ * sg ν) • N.Θ μ ν)

/-- **All inputs.** `V` are the labels of all local fields of the notes, without the identity. -/
structure GapInputs extends TargetReconstruction.Inputs where
  names : Names V
  graded : Graded o j d δ δstar names
  named : Named o G j names z y
  /-- **Step 28** (*paper*), with the limit beside words in all local fields. `Inputs.charges` asks it beside the fields of the target only.
  This clause contains the statement of `Inputs.charges`. The proof takes `Q` and `Qstar` from here. -/
  charge : InSectors o G fun F => ∃ Q Qstar, Charges o F j δ δstar z y Q Qstar ∧
    ∀ α h, IsChargeSequence h → ∀ ψ ∈ F.words Set.univ, ∀ χ ∈ F.words Set.univ,
      Tendsto (fun R => ⟪(ψ : F.H), F.field (j (current z y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ : F.H), Q α χ⟫_ℂ)
  /-- **The multiplet of the supercurrent with its coefficients**, for one chirality (Steps 23, 26 and 27 name the fields; the coefficients are the leaf `HalfMultiplet` of #1686, *open*).
  These are equations between fields. So it is enough to prove them for the average. -/
  half : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → HalfT K
  /-- **The trace of the stress tensor is not zero** (leaf `RunningWitness` of #1686, *open*; the article mentions it in Section 1 and does not use it). -/
  trace_ne : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → ∑ μ, K.Θ μ μ ≠ 0
  /-- **The curl of the mirror current is a variation.** On #1686 this, `rotation_trivial` and `ring` follow from `expansion`, the multiplet and the leaves `ShortDistanceFrame` and
  `LatticeCharge` (*open*). -/
  curl : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → CurrentCurl K
  /-- **Undotted rotations act trivially on the cohomology of `Q̄₋`** (as for `curl`). -/
  rotation_trivial : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → RotationTrivial K
  /-- **Expansion at short distance** for two fields of dimension at most 5 (leaf `ExpansionBound` of #1686, *open*). -/
  expansion : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → Nonempty (K.ShortDistance 10 10)
  /-- **The ring relation** for the product of two bilinears (as for `curl`). -/
  ring : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → ∃ S : K.ShortDistance 6 6, K.RingRelation S
  /-- **The vacuum expectation value of the bilinear is not zero** (leaves `TwistedPair`, `NullOnP`, `PeriodicEstimate`, `SameExpansion` of #1686, *open*). For the average it is zero. -/
  condensate : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ δstar names F K) → Condensate K

/-- `GoT.MassGap` for the theory with the fields of the target: the joint spectrum of energy and momentum is the point zero and a part of `{p₃ ≥ 0, p² ≥ d²}`, and `P₃ ≥ d` on
vectors orthogonal to the vacuum. The number `d` depends on the sector. -/
def Gapped (T : QuantumTheory) : Prop :=
  ∃ m : ℝ, 0 < m ∧
    (∀ f : 𝓢(Space, ℂ), Disjoint (tsupport fun p : Space => ∫ a : Space, exp (I * lorentzForm p a) * f a) {p | p = 0 ∨ 0 ≤ p 3 ∧ m ^ 2 ≤ lorentzForm p p} →
      ∀ ψ, ∫ a : Space, f a • T.poincare a 1 ψ = 0) ∧
    ∀ ψ ∈ T.domain, ⟪T.vacuum, ψ⟫_ℂ = 0 → m * ‖ψ‖ ^ 2 ≤ (⟪ψ, T.momentum 3 ψ⟫_ℂ).re

/-- The text of `Paper.SuperYangMills` with one more property in almost every sector: the mass gap. -/
def SuperYangMillsWithGap : Prop :=
  ∃ (c : Paper.SU2 → ℝ) (N : ℕ → ℕ+) (a β : ℕ → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (S : Type) (_ : MeasurableSpace S) (P : Measure S) (T : S → QuantumTheory),
    Paper.IsCutoff c ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto (fun n => (N n : ℝ) * a n) atTop atTop ∧ Tendsto β atTop atTop ∧
    (∀ n l m, ¬ (l.fermionic ↔ m.fermionic) → Z n l m = 0) ∧ IsProbabilityMeasure P ∧
    (∀ᵐ s ∂P, Paper.IsWightman (T s) ∧ Paper.Interacting (T s) ∧ Nonempty (Paper.Supersymmetry (T s)) ∧ Gapped (T s)) ∧
    ∀ {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ)), Paper.TimeOrdered f →
      Integrable (fun s => (T s).schwinger l f) P ∧
      Tendsto (fun n => Paper.latticeCorrelation (N := N n) (a n) (β n) c (Z n) l f) atTop (𝓝 (∫ s, (T s).schwinger l f ∂P))

/-- One family of sectors gives both results. -/
theorem SuperYangMillsWithGap.target (h : SuperYangMillsWithGap) : Paper.SuperYangMills := by
  obtain ⟨c, N, a, β, Z, S, m, P, T, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c, N, a, β, Z, S, m, P, T, h1, h2, h3, h4, h5, h6, h7, h8.mono fun s h => ⟨h.1, h.2.1, h.2.2.1⟩, h9⟩

/-- **The root for the mass gap.** -/
def GapRoot : Prop := Nonempty GapInputs → SuperYangMillsWithGap

end GapFromTarget
