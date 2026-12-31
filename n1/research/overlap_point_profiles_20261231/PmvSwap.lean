import PmvClaim
import ChVDense

/-!
# Field insertion and smearing commute on invariant vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

theorem shift_apply (x : E4) (g : Test) (y : E4) : shift x g y = g (y - x) := rfl

theorem translate (b : FieldLaws T) (V : T.L) {v : T.U.smooth} (p : Fixed T v)
    (g : Test) (x : E4) :
    T.U.trans x (T.field V g v) = (T.field V (shift x g) v : T.H) := by
  have e : (⟨T.U.trans x v,PoincareRep.trans_mem v.2 x⟩ : T.U.smooth) = v := Subtype.ext (p x)
  rw [b.field_trans V x g (shift x g) (by intro y; rw [shift_apply,add_sub_cancel_right]),e]

theorem convolution (b : FieldLaws T) (V : T.L) {v : T.U.smooth} (p : Fixed T v)
    (f g : Test) :
    Band.smear T.U f (T.field V g v) = (T.field V (Band.conv f g) v : T.H) := by
  have e (w : T.U.smooth) :
      ⟪(w : T.H),Band.smear T.U f (T.field V g v)⟫_ℂ =
        ⟪(w : T.H),(T.field V (Band.conv f g) v : T.H)⟫_ℂ := by
    obtain ⟨s,C,_,a⟩ := ChiralValues.controlled (T := T) b.field_bound V w v
    rw [Band.smear_apply,← integral_inner (T.U.smear_integrable f _)]
    simp only [inner_smul_right,translate b V p]
    exact GoT.Point.smear_functional _ s C a f g
  let y : T.U.smooth := ⟨_,Band.smear_mem_smooth T.U f (T.field V g v)⟩
  let z : T.U.smooth := T.field V (Band.conv f g) v
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (e (y-z))

theorem exchange (b : FieldLaws T) (V : T.L) {v : T.U.smooth} (p : Fixed T v)
    (f g : Test) :
    Band.smear T.U f (T.field V g v) = Band.smear T.U g (T.field V f v) := by
  rw [convolution b V p,convolution b V p,Band.conv_comm]

#print axioms PointProfiles.shift_apply
#print axioms PointProfiles.translate
#print axioms PointProfiles.convolution
#print axioms PointProfiles.exchange
end PointProfiles
