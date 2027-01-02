import SelectedSector.NullKernel
import SelectedSector.OrderDomain
import SelectedSector.SpectralCharge
import XuGap.SectorWard

/-! All domains are those of the single indicated sector. The
anticommutators are closed from their natural ordered domains.
No scalar condensate or mass threshold occurs in this result. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S L ι)

structure ClosedAlgebra (Z : ContinuumSector S L ι) : Prop where
  vacuum : ∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧
    Z.fields.susy.bar i Z.fields.vacuum = 0
  zero : Z.fields.susy.P 0 Z.fields.vacuum = 0
  generator : ∀ j, ∀ v : S.resolution.smooth, HasDerivAt (fun t : ℝ =>
    S.U (t • coordinateAxis j) v) (Complex.I • (Z.fields.susy.P j v:H)) 0
  ground : ∀ x : H, S.cut 0 x = ⟪(Z.fields.vacuum:H),x⟫_ℂ • (Z.fields.vacuum:H)
  rank : ∃ v : S.resolution.smooth, v ≠ 0 ∧ Z.fields.grade.core v = -v ∧
    Function.Injective (realEvaluation Z v) ∧
    Module.finrank ℝ (LinearMap.range (realEvaluation Z v)) = 4
  kernel : ∀ u, u ≠ 0 → ∀ x, ((hermitian Z u).closure S.resolution.dense).Rel x 0 ↔
    x ∈ Submodule.span ℂ ({(Z.fields.vacuum:H)} : Set H)
  grade : ∀ u, ((hermitian Z u).closure S.resolution.dense).Stable
    Z.fields.grade.sign (-Z.fields.grade.sign)
  spectral : ∀ {f}, BoundedSymbol f → ∀ u,
    ((chiral Z u).closure S.resolution.dense).Stable (S.read f) (S.read f) ∧
    ((chiral Z u).reverse.closure S.resolution.dense).Stable (S.read f) (S.read f) ∧
    ((hermitian Z u).closure S.resolution.dense).Stable (S.read f) (S.read f)
  adjoint : ∀ u x y, ((chiral Z u).closure S.resolution.dense).Dual x y ↔
      ((chiral Z u).reverse.closure S.resolution.dense).Rel x y
  reverse : ∀ u x y, ((chiral Z u).reverse.closure S.resolution.dense).Dual x y ↔
      ((chiral Z u).closure S.resolution.dense).Rel x y
  selfadjoint : ∀ u x y, ((hermitian Z u).closure S.resolution.dense).Dual x y ↔
      ((hermitian Z u).closure S.resolution.dense).Rel x y
  graph : ∀ u x y, ((hermitian Z u).closure S.resolution.dense).Rel x y ↔
    ∃ p q : H, ((chiral Z u).closure S.resolution.dense).Rel x p ∧
      ((chiral Z u).reverse.closure S.resolution.dense).Rel x q ∧ p+q = y
  orthogonal : ∀ u {x p q : H}, ((chiral Z u).closure S.resolution.dense).Rel x p →
    ((chiral Z u).reverse.closure S.resolution.dense).Rel x q → ⟪p,q⟫_ℂ = 0
  square : ∀ u x z, (∃ y, ((hermitian Z u).closure S.resolution.dense).Rel x y ∧
      ((hermitian Z u).closure S.resolution.dense).Rel y z) ↔
    ∀ {e : ℝ}, 0 ≤ e → (2:ℂ) • S.rayMoment e u x = S.cut e z
  nil : ∀ u x y,
    (((chiral Z u).closure S.resolution.dense).Rel x y →
      ((chiral Z u).closure S.resolution.dense).Rel y 0) ∧
    (((chiral Z u).reverse.closure S.resolution.dense).Rel x y →
      ((chiral Z u).reverse.closure S.resolution.dense).Rel y 0)
  same : ∀ u v x z,
    (graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (chiral Z u) (chiral Z v) w.fst w.snd} ↔ z = 0) ∧
    (graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (chiral Z u).reverse (chiral Z v).reverse w.fst w.snd} ↔ z = 0)
  mixed : ∀ u v x z, graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (chiral Z u) (chiral Z v).reverse w.fst w.snd} ↔
    ∀ {e : ℝ}, 0 ≤ e →
      (2:ℂ) • (spinEval u (fun i => spinEval (conj v) (S.pauli e i))) x = S.cut e z
  real : ∀ u v x z, graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (hermitian Z u) (hermitian Z v) w.fst w.snd} ↔
    ∀ {e : ℝ}, 0 ≤ e →
      (2:ℂ) • (spinEval u (fun i => spinEval (conj v) (S.pauli e i))) x +
      (2:ℂ) • (spinEval v (fun i => spinEval (conj u) (S.pauli e i))) x = S.cut e z
  natural : ∀ u v x, (∃ z, bracketGraph (hermitian Z u) (hermitian Z v) x z) ↔
      (∃ y, ((hermitian Z u).closure S.resolution.dense).Rel x y) ∧
      (∃ y, ((hermitian Z v).closure S.resolution.dense).Rel x y) ∧
      ∃ z, (((hermitian Z u).product (hermitian Z v)).closure S.resolution.dense).Rel x z

variable [TopologicalSpace.SeparableSpace L]

theorem closed_algebra (h : ∃ v : S.resolution.smooth, v ≠ 0 ∧ Z.fields.grade.core v = -v)
    (hg : ∀ j, ∀ v : S.resolution.smooth, HasDerivAt (fun t : ℝ =>
       S.U (t • coordinateAxis j) v) (Complex.I • (Z.fields.susy.P j v:H)) 0) :
    ClosedAlgebra Z := by
  obtain ⟨v,hv,hodd⟩ := h
  have he : S.cut 0 v ≠ v := fun hx => hv (Subtype.ext (hx.symm.trans (odd_ground Z v hodd)))
  exact ⟨Z.vacuum_susy,Z.ground_energy,hg,S.vacuum_projection Z.fields.vacuum
    Z.fields.normalized Z.ground Z.unique,
    ⟨v,hv,hodd,separates_excited Z v he,rank_excited Z v he⟩,
    fun _ hu => kernel_without_gap Z hu,grade_graph Z,fun hf => spectral_charge Z hf,
    charge_adjoint Z,reverse_adjoint Z,charge_selfadjoint Z,charge_parts Z,parts_orthogonal Z,
    square_graph Z,closed_nil Z,same_chirality Z,mixed_graph Z,real_graph Z,natural_domain Z⟩

#print axioms XuGap.SelectedSector.ClosedAlgebra
#print axioms XuGap.SelectedSector.closed_algebra
end XuGap.SelectedSector
