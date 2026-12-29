import XuGap.ActualStationaryNativeColorDeck948
import XuGap.ActualStationaryNativePhysicalStep948

/-! Original one-plane magnetic fundamental covering link, before
Ad. Absorbed seam is not a fundamental physical covering link under
an endpoint gauge change without the central projective correction. -/
namespace XuGap.ActualStationaryFundamentalDeckCorrection944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2 Site)
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.ActualStationaryNativeColorDeck948
noncomputable section

theorem centerSU_commute (u:SU2):Commute centerSU u:=by
  show centerSU*u=u*centerSU
  apply link_inj
  change unitaryLink (centerSU*u)=unitaryLink (u*centerSU)
  rw [unitary_product,unitary_product]
  have he:unitaryLink centerSU=centralMinus:=by
    unfold centerSU
    exact special_unit _ _
  rw [he]
  exact centralMinus_central _

theorem fundamentalGammaEndpoint (k w:Shift) (u:SU2):
    gammaSU k*(u*gammaSU w)*(gammaSU (k+w))⁻¹=
      centerSU^(k 0*w 1)*(gammaSU k*u*(gammaSU k)⁻¹):=by
  calc
    _=(gammaSU k*u*(gammaSU k)⁻¹)*(gammaSU k*gammaSU w)*(gammaSU (k+w))⁻¹:=by group
    _=(gammaSU k*u*(gammaSU k)⁻¹)*centerSU^(k 0*w 1):=by
      rw [gamma_center_product]
      group
    _=_:=((centerSU_commute _).zpow_left _).eq.symm

variable {n:ℕ}
def trueCoverLink (A:Config n) (x:Site n) (i:Fin 4) (k:Shift):SU2:=
  gammaSU k*A (x,i)*(gammaSU k)⁻¹

def correctedSeamLink (A:Config n) (x:Site n) (i:Fin 4) (k:Shift):SU2:=
  (centerSU^(k 0*(wind x i) 1))⁻¹*
    (gammaSU k*seam A (x,i)*(gammaSU (k+wind x i))⁻¹)

theorem correctedSeamLink_true (A:Config n) (x:Site n) (i:Fin 4) (k:Shift):
    correctedSeamLink A x i k=trueCoverLink A x i k:=by
  unfold correctedSeamLink trueCoverLink
  change (centerSU^(k 0*(wind x i) 1))⁻¹*
    (gammaSU k*(A (x,i)*gammaSU (wind x i))*(gammaSU (k+wind x i))⁻¹)=_
  rw [fundamentalGammaEndpoint]
  group

end
end XuGap.ActualStationaryFundamentalDeckCorrection944
#print axioms XuGap.ActualStationaryFundamentalDeckCorrection944.centerSU_commute
#print axioms XuGap.ActualStationaryFundamentalDeckCorrection944.fundamentalGammaEndpoint
#print axioms XuGap.ActualStationaryFundamentalDeckCorrection944.correctedSeamLink_true
