import ShcProjection
import FixfBasis

/-!
# Moving arguments for a sequence of bilinear maps tested on coordinate pairs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {V W H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem entry_limit {A : ℕ → V →ₗ[ℂ] W →ₗ[ℂ] H} {B : V →ₗ[ℂ] W →ₗ[ℂ] H}
    (f : ∀ j k, Tendsto (fun i => A i (basis V j) (basis W k)) atTop
      (𝓝 (B (basis V j) (basis W k))))
    {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) {x : ℕ → V} {y : ℕ → W} {v : V} {w : W}
    (a : Tendsto x atTop (𝓝 v)) (b : Tendsto y atTop (𝓝 w)) :
    Tendsto (fun i => A (σ i) (x i) (y i)) atTop (𝓝 (B v w)) := by
  let L := fun i => (A (σ i)).flip (y i)
  have e (j) : Tendsto (fun i => L i (basis V j)) atTop (𝓝 (B.flip w (basis V j))) :=
    basis_limit (A := fun i => A i (basis V j)) (B := B (basis V j)) (f j) hs b
  exact basis_limit (A := L) (B := B.flip w) e tendsto_id a

theorem bilinear_limit (B : V →ₗ[ℂ] W →ₗ[ℂ] H)
    {x : ℕ → V} {y : ℕ → W} {v : V} {w : W}
    (a : Tendsto x atTop (𝓝 v)) (b : Tendsto y atTop (𝓝 w)) :
    Tendsto (fun i => B (x i) (y i)) atTop (𝓝 (B v w)) :=
  entry_limit (A := fun _ => B) (B := B) (fun _ _ => tendsto_const_nhds) tendsto_id a b

variable [FiniteDimensional ℂ H]

theorem discrepancy_apply (K : Submodule ℂ V) (L : Submodule ℂ W) (D : Submodule ℂ H)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] H) (x : V) (y : W) :
    discrepancy K L D B x y =
      B (proj K x) (proj L y) - proj D (B (proj K x) (proj L y)) := rfl

def Along (K : ℕ → Submodule ℂ V) (L : ℕ → Submodule ℂ W) (D : ℕ → Submodule ℂ H)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] H) : Prop :=
  ∀ (σ : ℕ → ℕ) (x : ℕ → V) (y : ℕ → W) (v : V) (w : W), Tendsto σ atTop atTop →
    (∀ i, x i ∈ K (σ i)) → (∀ i, y i ∈ L (σ i)) →
    Tendsto x atTop (𝓝 v) → Tendsto y atTop (𝓝 w) →
    ∃ z : ℕ → H, (∀ i, z i ∈ D (σ i)) ∧ Tendsto z atTop (𝓝 (B v w))

#print axioms FrameRotation.entry_limit
#print axioms FrameRotation.bilinear_limit
#print axioms FrameRotation.discrepancy_apply
#print axioms FrameRotation.Along
end FrameRotation
