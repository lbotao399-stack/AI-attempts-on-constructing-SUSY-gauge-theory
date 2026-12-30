import LfiTargets

/-!
# Two actions and the fixed column tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

abbrev GroupPair := SL2 × SL2

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def inFrame (ρ : GroupPair →* Module.End ℂ V) (J : V ≃ₗ[ℂ] W)
    (g : GroupPair) : Module.End ℂ W :=
  J.toLinearMap.comp ((ρ g).comp J.symm.toLinearMap)

variable {T : Theory} {M : LatticeDag.RingSplit.Free}

def action (h : LabelRotations T) (N : ℕ) : GroupPair →* Module.End ℂ (T.dim N) where
  toFun g := (T.rot g).restrict (h.rot_dim g N)
  map_one' := by
    ext v
    change T.rot 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' g k := by
    ext v
    change T.rot (g*k) v.val = T.rot g (T.rot k v.val)
    rw [map_mul]
    rfl

def RotLimit (F : Frame M T) : Prop :=
  ∀ g N σ u v, Tendsto σ atTop atTop → F.To N σ u v →
    F.To N σ (fun i => T.rot g (u i)) (M.rot N g v)

def Equivalent (M : LatticeDag.RingSplit.Free) (T : Theory) : Prop :=
  ∀ N, ∃ e : T.dim N ≃ₗ[ℂ] M.X N, ∀ g (V W : T.dim N),
    (W : T.L) = T.rot g V → e W = M.rot N g (e V)

def basis (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :=
  Module.finBasis ℂ V

def RotColumns (h : LabelRotations T) (F : Frame M T) (N : ℕ) (g : GroupPair) : Prop :=
  ∀ j, Tendsto (fun i => inFrame (action h N) (F.J N i) g (basis (M.X N) j))
    atTop (𝓝 (M.rot N g (basis (M.X N) j)))

def ChargeColumns (F : Frame M T) : Prop :=
  ∀ α N j, F.To (N+1) id
    (fun i => F.c i • T.δb α ((F.J N i).symm (basis (M.X N) j) : T.L))
    (M.δb N α (basis (M.X N) j))

abbrev CompactPair := {g : GroupPair // g.1.1 ∈ unitary M2 ∧ g.2.1 ∈ unitary M2}

abbrev ActionSpace (T : Theory) (N : ℕ) :=
  Module.End ℂ (T.dim N) × Module.End ℂ (freeM.X N)

def together (h : LabelRotations T) (N : ℕ) (g : GroupPair) : ActionSpace T N :=
  (action h N g, freeM.rot N g)

def Covers (h : LabelRotations T) (N : ℕ) (s : Finset CompactPair) : Prop :=
  ∀ g, together h N g ∈ Submodule.span ℂ ((fun k : CompactPair => together h N k.val) '' (s : Set CompactPair))

#print axioms FrameRotation.GroupPair
#print axioms FrameRotation.inFrame
#print axioms FrameRotation.action
#print axioms FrameRotation.RotLimit
#print axioms FrameRotation.Equivalent
#print axioms FrameRotation.basis
#print axioms FrameRotation.RotColumns
#print axioms FrameRotation.ChargeColumns
#print axioms FrameRotation.CompactPair
#print axioms FrameRotation.ActionSpace
#print axioms FrameRotation.together
#print axioms FrameRotation.Covers
end FrameRotation
