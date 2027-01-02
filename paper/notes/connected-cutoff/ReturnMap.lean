import FockTransport
import NativeSea

/-! # Moving the cut on both states before reading the source

Undo the native tensor reassociation, move the seam on both legs,
and undo the one-particle colour change on exterior powers. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase YM.CF.Mir
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n m : Type*} [LinearOrder n] [LinearOrder m] [Fintype n] [Fintype m]

def returnWave (e : n ≃ m) (V : Matrix m n ℂ) (hV : V * Vᴴ = 1) (x : Wave m) : Wave n :=
  pailL e.toEmbedding ∅ (acts (star (quantU (rotate e V hV)).val) x)

theorem return_transport (e : n ≃ m) (V : Matrix m n ℂ) (hV : V * Vᴴ = 1) (x : Wave n) :
    returnWave e V hV (transport e V hV x) = x := by
  rw [returnWave,transport,act_unit]
  exact pourL _ _ (shelfG e) _

variable {N a B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}

def unseam (c d : Site N) (x : Wave (Single N)) : Wave (Model N) :=
  acts (quantU (fringe c d)).val (pailL (helix N).symm.toEmbedding ∅ x)

theorem unseam_ref (c d : Site N) :
    unseam c d (mateK N) = linearB N := by
  have v : filled (cutM (upperP N)) (Cfield (uniqueR N)) = linearB N := by
    rw [filled,cutLine,cut_oneAct]
    rfl
  rw [unseam,mateK,cartsL,pourL _ _ (shelfG _),← v,← filled_twist,
    plane_diag,view_fringe,grade_fringe]

theorem unseam_changeM (P : Grasp Y B δ) (U : Skin a B)
    (k : P.roundZ ≤ (CSide a B).val) (g : Guard U δ) (cut : Site (CSide a B)) :
    unseam (northZ a B) cut (changeM P U firstM) =
      filled (occP cut (links U)) (Cfield (uniqueR (CSide a B))) := by
  rw [unseam,ConnectedCutoff.changeM_eq_filled P U k g,cartsL,
    pourL _ _ (shelfG _),← filled_twist,grade_fringe,lens,occP,occP,
    projector_twist (band _ _ _ (plaq_lens P.baseY g)),swingFringe]

end
end Paper.Occupied
