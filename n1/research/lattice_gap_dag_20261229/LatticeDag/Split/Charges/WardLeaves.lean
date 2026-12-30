import LatticeDag.Split.Charges.WardAlgebra
import LatticeDag.Xi
import LatticeDag.Witness.Limit

/-!
# `ChargeSpin`, `LabelAlgebra` and the conservation of the currents from flux identities

The leaf `EuclideanWard` (flux of `J`, `J̄` around a field) with three small statements: the flux of `Θ` is the translation, `J` and `J̄` are
vector-spinors, and two equal charges anticommute on the one field `R`.
OA is `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.WardLabels

open LatticeDag.Xi LatticeDag.FieldNodes

variable {P : Programme} {E : Euclid P}

/-- **Leaf, core.** The flux of `Θ_{·ν}` around a field is its derivative `∂_ν`. With `EuclideanWard` it is one theorem of the notes.
Source: OA `overlap_schedule_symmetry_dec26.md` Theorem 1, first line of (2), with `𝗉_ν` of (1): "$\omega(\mathsf p_\nu\overline O(V;g)\,W)=
-\omega(\overline O(V;\partial_\nu g)\,W)$". By the rule for derivatives the right side is the field `∂_ν V` on `g`. -/
def StressWard (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∀ ν, Ward (P.limit s).T ω (fun μ => (P.limit s).T.Θ μ ν) ((P.limit s).T.der ν)

/-- Not a leaf: it follows from `NameList.CurrentSpinHalf` (Halves.lean). `J` and `J̄` are vector-spinors under the rotations of the labels.
Source: OA `overlap_supercharge_algebra_dec25.md` Theorem 5 (38), (39). -/
def CurrentSpin (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → CurrentSpinT (P.limit s).T

/-- Not a leaf: it follows from `NameList.RSquareHalf` (Halves.lean). Two equal charges anticommute on the axial current `R`, a field of dimension 3. For all other fields it is proved.
Source: OA `overlap_supercharge_algebra_dec25.md` Theorem 1 (15), for the one field `R`. -/
def RSquare (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → RSquareT (P.limit s).T

theorem local_of_limit (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) {ω : Word (P.limit s).T.L → ℂ} (hω : IsLimitA s q e ω) :
    Local (P.limit s).T ω := by
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have r := rep_of_limit words s B hq he hω
  exact ⟨rules cl r, separating cl r, centered_of_limit B.onto hω, rotate cl r⟩

/-- A functional with the local rules and all fluxes exists for every limit theory. -/
theorem exists_local (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) 
    (s : Selection P.R) : ∃ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q ∧ StrictMono e ∧
      IsLimitA s q e ω ∧ Local (P.limit s).T ω := by
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s (built l c chosen s)
  exact ⟨id, e, _, strictMono_id, he, hω, local_of_limit l c chosen words s strictMono_id he hω⟩

/-- **The leaf `ChargeSpin`.** -/
theorem chargeSpin_of_ward (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) 
    (ward : EuclideanWard P) (cs : CurrentSpin P) : Charges.ChargeSpin P := by
  intro s e0
  obtain ⟨q, e, ω, hq, he, hω, L⟩ := exists_local l c chosen words s
  have B := built l c chosen s
  exact chargeSpin L B.rotations (cs s e0) (ward s B.onto e0 q e ω hq he hω)

/-- **The leaf `LabelAlgebra`.** -/
theorem labelAlgebra_of_ward (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) 
    (ward : EuclideanWard P) (stress : StressWard P) (cs : CurrentSpin P) (sq : RSquare P) (ch : Charges.ChiralLabels P)
    (cv : Charges.CurrentVariations P) : Charges.LabelAlgebra P := by
  intro s e0
  obtain ⟨q, e, ω, hq, he, hω, L⟩ := exists_local l c chosen words s
  have B := built l c chosen s
  have w := ward s B.onto e0 q e ω hq he hω
  exact labelAlgebra L w (stress s B.onto e0 q e ω hq he hω) (cs s e0) (chargeSpin L B.rotations (cs s e0) w) (cv s e0) (ch s e0).chiral (sq s e0)

/-- **The currents are conserved**, from the fluxes alone. -/
theorem currentConserved_of_ward (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) 
    (ward : EuclideanWard P) (stress : StressWard P) : Charges.CurrentConserved P := by
  intro s e0
  obtain ⟨q, e, ω, hq, he, hω, L⟩ := exists_local l c chosen words s
  have B := built l c chosen s
  have w := ward s B.onto e0 q e ω hq he hω
  exact ⟨fun α => conserved L (w α).1, fun α => conserved L (w α).2, fun ν => conserved L (stress s B.onto e0 q e ω hq he hω ν)⟩

end LatticeDag.WardLabels
