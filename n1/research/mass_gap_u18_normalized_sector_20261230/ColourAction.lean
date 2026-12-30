import PhysicalSector.ColourVolume
import PhysicalSector.JetSymbols

/-! The action on the free colour functions is the transpose of the
matrix acting on the ordered raw generators. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

theorem colour_single (u : SU2) (a : Fin 3) (z : Spin × Spin) :
    (LinearMap.pi (fun i => ∑ j, (colourTranspose u i j:ℂ) •
      (LinearMap.proj j : Lett →ₗ[ℂ] Spin × Spin))) (Pi.single a z) =
    ∑ b, (adjColor u a b:ℂ) • (Pi.single b z : Lett) := by
  funext i
  simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply, colourTranspose, smul_ite]

theorem turn_after (u v : SU2) : (turn u).comp (turn v) = turn (v*u) := by
  ext b
  simp only [Function.comp_apply, AlgHom.comp_apply, turn_ι, map_sum, map_smul,
    colour_multiplication, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem turn_symbol (u : SU2) :
    jetSymbol.comp (turn u) = (colour (colourTranspose u)).comp jetSymbol := by
  ext b
  simp only [Function.comp_apply, AlgHom.comp_apply, turn_ι, map_sum, map_smul,
    jetSymbol, FreeAlgebra.lift_ι_apply, map_add, gaugeSymbol, weylSymbol,
    colour, sub, lift_ev, lift_od, LinearMap.comp_apply, colour_single, smul_add, Finset.sum_add_distrib]

theorem invariant_symbol {n : ℕ} {p : Raw} (hp : jetSymbol p ∈ Low n) (u : SU2) :
    jetSymbol (turn u p) = jetSymbol p := by
  have h := (Submodule.mem_iInf _).mp hp.2
    (⟨colourTranspose u,transpose_special u⟩ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  exact (DFunLike.congr_fun (turn_symbol u) p).trans h

#print axioms PhysicalSector.colour_single
#print axioms PhysicalSector.turn_after
#print axioms PhysicalSector.turn_symbol
#print axioms PhysicalSector.invariant_symbol
end PhysicalSector
