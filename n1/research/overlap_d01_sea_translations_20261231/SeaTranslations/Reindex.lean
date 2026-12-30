import SeaTranslations.Permute

/-! A spatial permutation transports spin blocks, and their signs or matrices can be inserted after the transport. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ}

def sites (p : Equiv.Perm (Site n)) : BasisMove n where
  V := blockShift p (fun _ => (1:FiberM))
  leftU := blockShift_unitaryL _ _ (fun _ => by rw [star_one,one_mul])
  rightU := blockShift_unitaryR _ _ (fun _ => by rw [star_one,one_mul])

variable (p : Equiv.Perm (Site n))

theorem sites_spin (M : SpinM) :
    (sites p).V * liftSpin M = liftSpin M * (sites p).V := by
  change blockShift p (fun _ => (1:FiberM)) * _ = _ * blockShift p (fun _ => (1:FiberM))
  rw [liftSpin_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,one_mul,mul_one]

theorem sites_charge : PreservesCharge (sites p) := by
  have h : (star (sites p).V)ᵀ = (sites p).V := by
    change ((sites p).V).map star = _
    ext i j
    by_cases e : j.1 = p i.1 <;> simp [sites,blockShift,e,Matrix.one_apply]
  rw [PreservesCharge,h,charge,sites_spin]

theorem sites_slot (x : Site n) (l : Fin 4) (a : Fin 3) :
    At (sites p) (x,l,a) (p x,l,a) := by
  rintro ⟨y,k⟩ h
  by_cases e : y = p x
  · subst y
    have z : (l,a) ≠ k := fun t => h (congrArg (fun i => (p x,i)) t.symm)
    simp [sites,blockShift,Matrix.one_apply,z]
  simp [sites,blockShift,e]

#print axioms XuGap.SeaTranslations.sites
#print axioms XuGap.SeaTranslations.sites_spin
#print axioms XuGap.SeaTranslations.sites_charge
#print axioms XuGap.SeaTranslations.sites_slot

end XuGap.SeaTranslations
