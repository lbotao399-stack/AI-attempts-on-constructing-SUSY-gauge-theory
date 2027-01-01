import FrameRotations.Natural
import Recon.Compose.Free
import Recon.Proof.Grade
import Recon.Proof.Colour
import Recon.Proof.QuarterWeights

/-! The rotation product on the free multiplet uses the actual inclusion and projection. The representation laws follow before any limit is taken. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open Recon.Free
namespace FrameRotations

theorem spin_one (p : Spin) : rS 1 p = p := by
  have a : rS 1 = AlgHom.id ℂ Spin := by
    apply MvPolynomial.algHom_ext
    rintro (j|j)
    · exact rS_μ_right 1 j
    · exact rS_μb_left 1 j
  rw [a]
  rfl

theorem alg_one (v : FreeModel.Alg) : rotA 1 v = v :=
  alg_ext (φ := rotA 1) (ψ := AlgHom.id ℂ _) (by simp [spin_one])
    (by simp [spin_one]) (by simp [spin_one]) (by simp [spin_one]) v

theorem free_one (N : ℕ) (x : freeM.X N) : freeM.rot N 1 x = x := by
  apply Recon.Free.inc_inj
  exact (inc_rot grade colour' 1 x).trans (alg_one _)

theorem free_mul (N : ℕ) (g h : G) (x : freeM.X N) :
    freeM.rot N (g*h) x = freeM.rot N g (freeM.rot N h x) := by
  apply Recon.Free.inc_inj
  change inc N (rt N (g*h) x) = inc N (rt N g (rt N h x))
  rw [inc_rot grade colour',inc_rot grade colour',inc_rot grade colour',rotMul g h]

def natural (N : ℕ) : G →* Module.End ℂ (freeM.X N) where
  toFun := freeM.rot N
  map_one' := LinearMap.ext (free_one N)
  map_mul' g h := LinearMap.ext (free_mul N g h)

end FrameRotations

#print axioms FrameRotations.spin_one
#print axioms FrameRotations.alg_one
#print axioms FrameRotations.free_one
#print axioms FrameRotations.free_mul
