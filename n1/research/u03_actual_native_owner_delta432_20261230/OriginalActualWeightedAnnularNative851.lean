import OriginalActualOwnerNativeAnchorAffineBind851
import OriginalActualAnnularOwnerReserve851
import Mathlib.Tactic

/-! Original (11.5) annular lower directly from the native actual
selected fine/noise affine Taylor rows and coarse mismatch/defect.
All actual owner masks and channel square roots are shared; neither
a separate hAnn nor a second scalar weight is supplied. -/
namespace XuGap.ActualWeightedAnnularNative851
open Matrix ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
 ActualNativeCurvatureChord851 ActualAnnularOwnerReserve851 ActualAnnularAffineReserve851
 ActualNativeOwnerRawReserve851 ActualOwnerEnergyBinding851 ActualOwnerNativeAnchorAffineBind851
 ActualCompulsoryOwnerFinal851
open scoped BigOperators
noncomputable section
variable {Y F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
 [DecidableEq F][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
variable (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def annularPhysicalLoss (outer:Y→Bool)(fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)
    (A E V Dm Dg:ℝ)(h:H):ℝ:=
  6*A*E*((rawOwned outer (fine h)).card:ℝ)+3*A*E*((rawOwned outer (noise h)).card:ℝ)+
    ((X h).cdc*(X h).tc^4/8+6*V*Dm+3*V^2*Dg)*((rawOwned outer (coarse h)).card:ℝ)

omit [DecidableEq F] in
theorem actualWeightedNativeAnnular (outer:Y→Bool)(fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)
    (affF:H→F→Fin 2→Fin 3→ℝ)(affB:H→B→Fin 3→ℝ)(selF:H→F→Bool)(selB:H→B→Bool)
    (w:H→ℝ)(hw:∀ h,0≤w h)
    (A E V Dm Dg:ℝ)(hA:0≤A)(hE:0≤E)(hV:0≤V)
    (hcd:∀ h,0≤(X h).cd)(hκ:∀ h,0≤(X h).κ)(hcdc:∀ h,0≤(X h).cdc)
    (hFine:∀ h p,outer (fine h p)=true→chord ((X h).fineGroup p)≤(X h).t ∧ (X h).eval.mask p=true)
    (hFT:∀ h p,outer (fine h p)=true→∀ i c,|trueFineResidual (X h) p i c|≤A)
    (hFA:∀ h p,outer (fine h p)=true→∀ i c,|affF h p i c|≤A)
    (hFE:∀ h p,outer (fine h p)=true→∀ i c,|trueFineResidual (X h) p i c-affF h p i c|≤E)
    (hBT:∀ h b,outer (noise h b)=true→∀ c,|trueNoiseResidual (X h) b c|≤A)
    (hBA:∀ h b,outer (noise h b)=true→∀ c,|affB h b c|≤A)
    (hBE:∀ h b,outer (noise h b)=true→∀ c,|trueNoiseResidual (X h) b c-affB h b c|≤E)
    (hCoarse:∀ h q,outer (coarse h q)=true→chord ((X h).coarseGroup q)≤(X h).tc)
    (hCarry:∀ (h:H)(q:CC C),|carry (X h).eval q|≤V)
    (hMismatch:∀ h q,outer (coarse h q)=true→∀ i:Fin 2,∀ a:Fin 3,
      |((X h).eval.Mᵀ *ᵥ eAll (X h).eval) (q,i,a)-(X h).eval.coarse (q,i,a)|≤Dm)
    (hDefect:∀ h q,outer (coarse h q)=true→∀ i:Fin 2,∀ a:Fin 3,
      ∑ p:CC C,|defectMatrix (X h).eval (q,i,a) p|≤Dg):
    (-∑ h:H,w h*annularPhysicalLoss X outer fine noise coarse A E V Dm Dg h)≤
      ∑ h:H,(w h*rawOwnedEnergy outer (fine h) (noise h) (coarse h) (compl h) (X h).eval+
        negativeAffine outer (physicalAffineAnchor (fine h) (noise h))
          (physicalAffineSelected (selF h) (selB h)) (weightedPhysicalAffine (w h) (affF h) (affB h))) :=by
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro h _
  have hmem {P:Type}[Fintype P](a:P→Y)(p:P)(hp:p∈rawOwned outer a):outer (a p)=true:=by
    classical
    exact (Finset.mem_filter.mp hp).2
  have hh:=actualAnnularOwnerReserve (X h) (rawOwned outer (fine h)) (rawOwned outer (noise h))
    (rawOwned outer (coarse h)) (rawOwned outer (compl h)) (affF h) (affB h) (selF h) (selB h)
    A E V Dm Dg (hcd h) (hκ h) (hcdc h) hA hE hV
    (fun p hp=>hFine h p (hmem _ _ hp)) (fun p hp=>hFT h p (hmem _ _ hp))
    (fun p hp=>hFA h p (hmem _ _ hp)) (fun p hp=>hFE h p (hmem _ _ hp))
    (fun b hb=>hBT h b (hmem _ _ hb)) (fun b hb=>hBA h b (hmem _ _ hb))
    (fun b hb=>hBE h b (hmem _ _ hb)) (fun q hq=>hCoarse h q (hmem _ _ hq))
    (hCarry h) (fun q hq=>hMismatch h q (hmem _ _ hq)) (fun q hq=>hDefect h q (hmem _ _ hq))
  have hh' := mul_le_mul_of_nonneg_left hh (hw h)
  rw [actualRawOwnedNative,actualWeightedAffineSum outer (fine h) (noise h) (selF h) (selB h)
    (affF h) (affB h) (w h) (hw h)]
  unfold annularPhysicalLoss
  nlinarith only [hh']

end
end XuGap.ActualWeightedAnnularNative851
#print axioms XuGap.ActualWeightedAnnularNative851.actualWeightedNativeAnnular
