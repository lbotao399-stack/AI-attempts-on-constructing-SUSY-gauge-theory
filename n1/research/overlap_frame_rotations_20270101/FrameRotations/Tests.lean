import FrameRotations.Tori
import FrameRotations.FreeAction

/-! Only two fixed rotation matrices need to be compared at each level, on stationary inputs and along the original sequence. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T}

def Read (l : LabelRotations T) (F : Frame freeM T) (N : ℕ) (k : K) : Prop :=
  Columns (transported (F.J N) (action l N k.1)) (freeM.rot N k.1)

def Rotations (l : LabelRotations T) (F : Frame freeM T) : Prop :=
  ∀ N, Read l F N first ∧ Read l F N second

variable {l : LabelRotations T}

theorem sampled (h : Rotations l F) (g : G) (N : ℕ) :
    Columns (transported (F.J N) (action l N g)) (freeM.rot N g) := by
  haveI : FiniteDimensional ℂ (T.dim N) :=
    FiniteDimensional.of_injective (F.J N 0).toLinearMap (F.J N 0).injective
  exact two_columns (F.J N) (polynomial l N) (τ := natural N) (free_pol N)
    (h N).1 (h N).2 g

theorem limit_of_two (h : Rotations l F) : Limit F := by
  rintro g N τ v x u ⟨a,e,t⟩
  refine ⟨fun i => action l N g (a i),fun i => congrArg (T.rot g) (e i),?_⟩
  have z := columns (sampled h g N) u t
  simpa only [transported,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using z

theorem of_limit (l : LabelRotations T) (h : Limit F) : Rotations l F := by
  have q (N) (k : K) : Read l F N k :=
    fun j => pointwise (moving l h N) k.1 (Module.finBasis ℂ _ j)
  exact fun N => ⟨q N first,q N second⟩

theorem tests_iff (l : LabelRotations T) (F : Frame freeM T) :
    Rotations l F ↔ Limit F := ⟨limit_of_two,of_limit l⟩

theorem same_of_two (h : Rotations l F) (N : ℕ) :
    ∃ e : T.dim N ≃ₗ[ℂ] freeM.X N, ∀ g (V W : T.dim N), (W : T.L) = T.rot g V →
      e W = freeM.rot N g (e V) :=
  same l (limit_of_two h) N

end FrameRotations

#print axioms FrameRotations.sampled
#print axioms FrameRotations.limit_of_two
#print axioms FrameRotations.of_limit
#print axioms FrameRotations.tests_iff
#print axioms FrameRotations.same_of_two
