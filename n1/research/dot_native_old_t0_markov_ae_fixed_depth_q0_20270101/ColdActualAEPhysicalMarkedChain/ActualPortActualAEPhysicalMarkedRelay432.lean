import ActualPaperNativeOriginalAEBalance432

/-! Physical marked receiver on the same literal AE carrier and balance. The exact physical push hRead and marked integrability remain explicit; scalar gauge hBeam supplies only the shared denominator. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {m C B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable {R:GramM (Scree.mid m B)}{P:Grasp Y B e}{A:Loom (Scree.mid m B)}
variable {R':GramM (Scree.mid C B)}{A':Loom (Scree.mid C B)}
variable {G:Ratio (Scree.mid m B) (Scree.mid C B)}
variable {T:StepData (More (Scree.mid m B)) (More (Scree.mid C B))}
variable {q:YM.Push.SectorMeasure.Chi}{d:ℝ}{Q:Op SU.Slot}
local notation "N₀"=>Scree.mid m B
local notation "N₁"=>Scree.mid C B


theorem actualPortActualAEPhysicalMarkedRelay432
    (K:T.IsKernel R'.beta group)
    (ht:Integrable (fun X:Orbit N₀×Orbit N₁=>integrated P A R' A' G T q d Q X.1 X.2)
      ((Scree.city N₀).prod (Scree.city N₁)))
    (hOut:∀ᵐV:Orbit N₀∂Scree.city N₀,Scree.stove P A R' A' G T q d Q V=denZ R P A V)
    (hBeam:∀V:Orbit N₀,∀W:Orbit N₁,
      inner ℂ (mateK N₀) (integrated P A R' A' G T q d Q V W)=
        T.density R'.beta W.1 V.1 • inner ℂ (mateK N₁) (denZ R' P A' W))
    (f:Orbit N₀→Phys N₀→L[ℂ]ℂ)(g:Orbit N₁→Phys N₁→L[ℂ]ℂ)
    (hm:Integrable (fun X:Orbit N₀×Orbit N₁=>f X.1 (integrated P A R' A' G T q d Q X.1 X.2))
      ((city N₀).prod (city N₁)))
    (hRead:∀ᵐ W:Orbit N₁∂city N₁,
      (∫ V:Orbit N₀,f V (integrated P A R' A' G T q d Q V W) ∂city N₀)=g W (denZ R' P A' W)):
    actualPaperNativeOriginalLinearMarked432 R P A f/partitionZ R P A=
      actualPaperNativeOriginalLinearMarked432 R' P A' g/partitionZ R' P A':=by
  have hprod:actualPaperNativeOriginalLinearMarked432 R P A f=
      ∫ X:Orbit N₀×Orbit N₁,f X.1 (integrated P A R' A' G T q d Q X.1 X.2)
        ∂((city N₀).prod (city N₁)):=by
    unfold actualPaperNativeOriginalLinearMarked432
    rw [integral_prod _ hm]
    apply integral_congr_ae
    filter_upwards [ht.prod_right_ae,hOut] with V hV hGood
    rw [←hGood]
    unfold Scree.stove
    exact ((f V).integral_comp_comm hV).symm
  rw [hprod,actualPaperNativeOriginalAEBalance432 K ht hOut hBeam,integral_prod_symm _ hm]
  congr 1
  exact integral_congr_ae hRead
end
end Paper
#print axioms Paper.actualPortActualAEPhysicalMarkedRelay432
