import OriginalActualWeightedAnnularNative851

/-! Exact original annular row primitive family and its generated
finite weighted loss (source candidate). -/
namespace XuGap.ActualFirstAnnularPrimitive432
open Matrix ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
 ActualNativeCurvatureChord851 ActualAnnularOwnerReserve851 ActualAnnularAffineReserve851
 ActualNativeOwnerRawReserve851 ActualOwnerEnergyBinding851 ActualOwnerNativeAnchorAffineBind851
 ActualCompulsoryOwnerFinal851 ActualWeightedAnnularNative851
open scoped BigOperators
noncomputable section
variable {Y F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
 [DecidableEq F][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
variable (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (outer:Y→Bool)(fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)
variable (affF:H→F→Fin 2→Fin 3→ℝ)(affB:H→B→Fin 3→ℝ)
variable (selF:H→F→Bool)(selB:H→B→Bool)(w:H→ℝ)

structure AnnularPrimitives where
  hw : ∀ h,0≤w h
  A : ℝ
  E : ℝ
  V : ℝ
  Dm : ℝ
  Dg : ℝ
  hA : 0≤A
  hE : 0≤E
  hV : 0≤V
  hcd : ∀ h,0≤(X h).cd
  hκ : ∀ h,0≤(X h).κ
  hcdc : ∀ h,0≤(X h).cdc
  hFine : ∀ h p,outer (fine h p)=true→chord ((X h).fineGroup p)≤(X h).t ∧ (X h).eval.mask p=true
  hFT : ∀ h p,outer (fine h p)=true→∀ i c,|trueFineResidual (X h) p i c|≤A
  hFA : ∀ h p,outer (fine h p)=true→∀ i c,|affF h p i c|≤A
  hFE : ∀ h p,outer (fine h p)=true→∀ i c,|trueFineResidual (X h) p i c-affF h p i c|≤E
  hBT : ∀ h b,outer (noise h b)=true→∀ c,|trueNoiseResidual (X h) b c|≤A
  hBA : ∀ h b,outer (noise h b)=true→∀ c,|affB h b c|≤A
  hBE : ∀ h b,outer (noise h b)=true→∀ c,|trueNoiseResidual (X h) b c-affB h b c|≤E
  hCoarse : ∀ h q,outer (coarse h q)=true→chord ((X h).coarseGroup q)≤(X h).tc
  hCarry : ∀ (h:H)(q:CC C),|carry (X h).eval q|≤V
  hMismatch : ∀ h q,outer (coarse h q)=true→∀ i:Fin 2,∀ a:Fin 3,
      |((X h).eval.Mᵀ *ᵥ eAll (X h).eval) (q,i,a)-(X h).eval.coarse (q,i,a)|≤Dm
  hDefect : ∀ h q,outer (coarse h q)=true→∀ i:Fin 2,∀ a:Fin 3,
      ∑ p:CC C,|defectMatrix (X h).eval (q,i,a) p|≤Dg

variable (p:AnnularPrimitives X outer fine noise coarse affF affB w)

def generatedAnnularLoss : ℝ :=
  ∑ h:H,w h*annularPhysicalLoss X outer fine noise coarse p.A p.E p.V p.Dm p.Dg h

theorem generatedAnnularLower :
    -generatedAnnularLoss X outer fine noise coarse affF affB w p ≤
      ∑ h:H,(w h*rawOwnedEnergy outer (fine h) (noise h) (coarse h) (compl h) (X h).eval+
        negativeAffine outer (physicalAffineAnchor (fine h) (noise h))
          (physicalAffineSelected (selF h) (selB h)) (weightedPhysicalAffine (w h) (affF h) (affB h))) :=
  actualWeightedNativeAnnular X
    outer fine noise coarse compl affF affB selF
    selB w p.hw p.A p.E p.V p.Dm p.Dg
    p.hA p.hE p.hV p.hcd p.hκ p.hcdc p.hFine p.hFT
    p.hFA p.hFE p.hBT p.hBA p.hBE p.hCoarse p.hCarry p.hMismatch
    p.hDefect
    

end
end XuGap.ActualFirstAnnularPrimitive432
