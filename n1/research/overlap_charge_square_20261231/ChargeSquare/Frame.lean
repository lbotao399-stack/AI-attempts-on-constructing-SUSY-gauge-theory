import ChargeSquare.Transport
import ChargeSquare.Weights
import Recon.Proof.Grade
import Recon.Proof.Colour
import Recon.Compose.Free

/-! One torus element suffices. We only use the exact rotation clause of the frame. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Recon.Free

theorem free_band (n : ℕ) (v : freeM.X n) :
    Roots (freeM.rot n spinPoint) (band n) v := by
  apply pull (inc n) (fun _ _ h => inc_inj h)
    (fun w => (inc_rot grade colour' spinPoint w).symm) (free_support (inc_low v)) rfl

/-- The precise piece of the actual short-distance frame used below. -/
def Matches (T : Theory) : Prop :=
  ∀ n, ∃ e : T.dim n ≃ₗ[ℂ] freeM.X n,
    ∀ V W : T.dim n, (W : T.L) = T.rot spinPoint V → e W = freeM.rot n spinPoint (e V)

theorem frame_matches {T : Theory} {F : Frame freeM T} (hf : F.Free3) : Matches T := by
  intro n
  obtain ⟨e,h⟩ := hf.same n
  exact ⟨e,h spinPoint⟩

theorem label_band {T : Theory} (r : LabelRotations T) (m : Matches T)
    {n : ℕ} {V : T.L} (d : V ∈ T.dim n) : Roots (T.rot spinPoint) (band n) V := by
  let R : Module.End ℂ (T.dim n) := (T.rot spinPoint).restrict (r.rot_dim spinPoint n)
  obtain ⟨e,h⟩ := m n
  let v : T.dim n := ⟨V,d⟩
  have hR : Roots R (band n) v :=
    pull e.toLinearMap e.injective (fun w => (h w (R w) rfl).symm) (free_band n (e v)) rfl
  exact push (T.dim n).subtype (fun _ => rfl) hR

end ChargeSquare

#print axioms ChargeSquare.free_band
#print axioms ChargeSquare.frame_matches
#print axioms ChargeSquare.label_band
