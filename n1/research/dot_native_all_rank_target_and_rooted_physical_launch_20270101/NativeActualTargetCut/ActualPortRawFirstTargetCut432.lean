import ActualPortRawFirstTargetUnmarked432
import ActualPortSeamGaussian432

/-! The ordinary unmarked target at the literal chosen AP cut,
not just the original native northZ boundary. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortRawFirstTargetCut432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (d:Site (CSide m B)):
    let N:=CSide m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let D:=(frame actualPortRealColorHom432 (links U) d).overlap
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*D))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 C)*
        star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  let N:=CSide m B
  have hs:Safe (frame matter (links U) (northZ m B)).H:=
    band matter (links U) (northZ m B) (plaq_lens P.baseY hU)
  have hReal:Safe (frame actualPortRealColorHom432 (links U) (northZ m B)).H:=by
    -- This is the previously proved same physical overlap Hermitian
    -- conjugacy. Keep the actual native Guard, not an extra cutoff.
    have hSym:Safe (frame actualPortSymmetricSquareHom432 (links U) (northZ m B)).H:=by
      rw [←actualPortMatterHermitianReindex432]
      exact actualIndexSafeReindex432 _ _ hs
    have hh:=actualPortColorChangeHermitian432 actualPortColorPauliUnitary432
      actualPortSymmetricSquareHom432 actualPortRealColorHom432
      (fun g=>rfl) (links U) (northZ m B)
    rw [←hh]
    exact hSym.twisted (actualPortColorChange432 N actualPortColorPauliUnitary432)
  have h:=actualPortSeamChargedBerezin432 d actualPortRealColorHom432 (links U)
    actualPortTargetChargeLight432 hReal (1:actualPortGrass432 (Tx N (Fin 3)))
  simp only [map_one,mul_one] at h
  rw [h]
  exact actualPortRawFirstTargetUnmarked432 P k U hU X ht
end
end Paper
#print axioms Paper.actualPortRawFirstTargetCut432
