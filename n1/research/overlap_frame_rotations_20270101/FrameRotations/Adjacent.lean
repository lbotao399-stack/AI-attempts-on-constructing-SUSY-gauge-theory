import FrameRotations.Level
import FrameRotations.Filtration

/-! Normalized means respect the original step exactly even when the two levels use unrelated quadratures. We do not assume monotonicity of the label dimensions. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T} {l : LabelRotations T}

theorem compatible {N : ℕ} (a : Level F l N) (b : Level F l (N+1)) (i : ℕ)
    (v : T.dim N) (y : T.dim (N+1)) (h : (y : T.L) = v) :
    b.A i y = freeM.inc N (a.A i v) := by
  apply ext_dual
  intro f
  change f (b.A i y) = (f ∘ₗ freeM.inc N) (a.A i v)
  rw [b.atNode,a.atNode]
  congr 1
  funext g
  have e : (action l (N+1) g⁻¹ y : T.L) = (action l N g⁻¹ v : T.L) :=
    congrArg (T.rot g⁻¹) h
  rw [F.step N i _ _ e,inc_equivariant]
  rfl

structure Iso (l : LabelRotations T) (N : ℕ) where
  e : T.dim N ≃ₗ[ℂ] freeM.X N
  fixed : ∀ g v, e (action l N g v) = freeM.rot N g (e v)

def Fits {N : ℕ} (x : Iso l N) (y : Iso l (N+1)) : Prop :=
  ∀ (v : T.dim N) (w : T.dim (N+1)), (w : T.L) = (v : T.L) → y.e w = freeM.inc N (x.e v)

def iso {N : ℕ} (a : Level F l N) {i : ℕ} (h : Bijective (a.A i)) : Iso l N :=
  ⟨LinearEquiv.ofBijective _ h,a.fixed i⟩

theorem adjacent {N : ℕ} (A : ∀ n, Level F l n) :
    ∃ (x : Iso l N) (y : Iso l (N+1)), Fits x y := by
  obtain ⟨i,h,k⟩ := ((A N).invertible.and (A (N+1)).invertible).exists
  exact ⟨iso _ h,iso _ k,compatible (A N) (A (N+1)) i⟩

end FrameRotations

#print axioms FrameRotations.compatible
#print axioms FrameRotations.adjacent
