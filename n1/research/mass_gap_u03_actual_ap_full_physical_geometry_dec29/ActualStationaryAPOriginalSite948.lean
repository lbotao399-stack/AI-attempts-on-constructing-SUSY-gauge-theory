import XuGap.ActualStationaryAPReflectionCut948
import XuGap.ActualStationaryReflectedEndpoint948

/-! The original physical lattice's canonical coordinate lift,
not an invented AP chart. The literal neutralSite third-axis spin
reflection supplies the endpoint cut factor between the two. -/
noncomputable section
namespace XuGap.ActualStationaryAPOriginalSite948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryReflectedEndpoint948 XuGap.ActualStationaryReflectedBandWidth948
open XuGap.ActualStationaryAPSpinCocycle948 XuGap.ActualStationaryAPReflectionCut948
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]

def originalSite (x:PSite n):Site n:=turnSite (neutralSite n x)

theorem originalSite_turn (x:PSite n):turnSite (originalSite x)=neutralSite n x:=by
  funext i
  by_cases h:i=2 <;> simp [originalSite,turnSite,h]

theorem originalSite_literal (x:PSite n):
    originalSite x=![ZMod.finEquiv n x.1,ZMod.finEquiv n x.2.1,
      ZMod.finEquiv n x.2.2.1,ZMod.finEquiv n x.2.2.2]:=by
  funext i
  fin_cases i <;> simp [originalSite,turnSite,neutralSite,chargeSite,fromFlat,signedCoord]

theorem original_site_endpoint (x:PSite n) (r:Index):
    originalSite (physicalEndpoint x r)=torusShift n (originalSite x) r:=by
  unfold originalSite physicalEndpoint
  rw [Equiv.apply_symm_apply]
  have h:=turn_shift (neutralSite n x) (turnA r)
  change torusShift n (turnSite (neutralSite n x)) (turnA (turnA r))=turnSite (torusShift n (neutralSite n x) (turnA r)) at h
  rw [turnA_twice] at h
  exact h.symm

def originalAPSign (ap:Fin 4→Bool) (x:PSite n) (r:Index):ℂ:=apSign ap (originalSite x) r

def originalCut (ap:Fin 4→Bool) (x:PSite n):ℂ:=cutPhase ap (originalSite x)

theorem original_cut_norm (ap:Fin 4→Bool) (x:PSite n):‖originalCut ap x‖=1:=cutPhase_norm ap _

theorem original_cut_real (ap:Fin 4→Bool) (x:PSite n):star (originalCut ap x)=originalCut ap x:=cutPhase_real ap _

theorem original_cut_sq (ap:Fin 4→Bool) (x:PSite n):originalCut ap x*originalCut ap x=1:=cutPhase_sq ap _

theorem native_original_ap_sign (ap:Fin 4→Bool) (x:PSite n) (r:Index):
    apSign ap (neutralSite n x) (turnA r)=
      originalCut ap x*originalAPSign ap x r*star (originalCut ap (physicalEndpoint x r)):=by
  have h:=apSign_reflect ap (originalSite x) r
  change apSign ap (turnSite (originalSite x)) (turnA r)=_ at h
  rw [originalSite_turn,←original_site_endpoint] at h
  exact h

end XuGap.ActualStationaryAPOriginalSite948
end
#print axioms XuGap.ActualStationaryAPOriginalSite948.originalSite_turn
#print axioms XuGap.ActualStationaryAPOriginalSite948.originalSite_literal
#print axioms XuGap.ActualStationaryAPOriginalSite948.original_site_endpoint
#print axioms XuGap.ActualStationaryAPOriginalSite948.native_original_ap_sign
