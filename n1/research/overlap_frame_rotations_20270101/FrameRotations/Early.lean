import FrameRotations.Tests
import ChargeSquare.Rotation

/-! The early rotation comparison requires neither charge convergence nor a compatible family of bases. At each level it suffices to approximate two given rotations on fixed columns with one coordinate system. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open LatticeGap.Xi
namespace FrameRotations

variable {T : Theory} {N : ℕ} {l : LabelRotations T}

def MatchesAt (l : LabelRotations T) (N : ℕ) (J : T.dim N ≃ₗ[ℂ] freeM.X N)
    (k : K) (ε : ℝ) : Prop :=
  ∀ j, let x := Module.finBasis ℂ (freeM.X N) j
       ‖J (action l N k.1 (J.symm x)) - freeM.rot N k.1 x‖ ≤ ε

def Approx (l : LabelRotations T) (N : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J, MatchesAt l N J first ε ∧ MatchesAt l N J second ε

def Euclidean (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ l : LabelRotations (P.limit s).T,
    ∀ N, Approx l N

theorem read_at {J : ℕ → T.dim N ≃ₗ[ℂ] freeM.X N} {k : K}
    (h : ∀ i : ℕ, MatchesAt l N (J i) k (1 / ((i : ℝ) + 1))) :
    Columns (transported J (action l N k.1)) (freeM.rot N k.1) := by
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => h i j)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximate (a : Approx l N) :
    ∃ e : T.dim N ≃ₗ[ℂ] freeM.X N, ∀ g (V W : T.dim N), (W : T.L) = T.rot g V →
      e W = freeM.rot N g (e V) := by
  choose J h k using fun i : ℕ => a (1 / ((i : ℝ) + 1)) (by positivity)
  haveI : FiniteDimensional ℂ (T.dim N) :=
    FiniteDimensional.of_injective (J 0).toLinearMap (J 0).injective
  have u := two_columns J (polynomial l N) (τ := natural N) (free_pol N) (read_at h) (read_at k)
  have b : Moving J (action l N) (freeM.rot N) := by
    intro g v x d
    have e := columns (u g) tendsto_id d
    simpa only [id_eq,transported,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,natural,MonoidHom.coe_mk,OneHom.coe_mk] using e
  obtain ⟨e,q⟩ := equivalent (polynomial l N) b
  refine ⟨e,fun g V W a => ?_⟩
  rw [show W = action l N g V from Subtype.ext a]
  exact q g V

theorem before_square {P : Programme} (h : Euclidean P) :
    ChargeSquare.RotationComparison P := fun s e l N => approximate (h s e l N)

end FrameRotations

#print axioms FrameRotations.read_at
#print axioms FrameRotations.approximate
#print axioms FrameRotations.before_square
