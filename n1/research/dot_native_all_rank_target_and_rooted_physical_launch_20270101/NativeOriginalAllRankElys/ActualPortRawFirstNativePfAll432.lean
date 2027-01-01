import ActualPortNativeSeaChargePfAll432
import ActualPortRawFirstBerezin432
import ActualPortRawFirstNativePf432
import ActualPortOriginalChangeMFirstFilled432
import YM.CF.Index.Split

/-! Original first-male native Pf on every actual spectral rank.
The natural rank is the rank of the literal spar projection;
the reference and Elys field are unmodified. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open YM.CF.Index.Section
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortRawFirstNativePfAll432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C:=postC X
    let G:=B0-(1-B0)
    let D:=B0*P0+(1-B0)*(1-P0)
    pf (C*G*D) Finset.univ=pf (C*G) Finset.univ*
      star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  rw [actualPortOriginalChangeMLightEq432,actualPortRawFirstFilled432 P k U hU X]
  let N:=CSide m B
  let s:=Tset N
  let C:=postC X
  let P0:=spar j firstM U
  rw [touchP]
  have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hP:=frame_first P.topB P.baseY (P.couture k firstM) hU
  have hBC:Commute (cutM s) C:=stoneQ X
  have href:‖pf C s‖=1:=pf_unit s ⟨C,LxxX X⟩ hc hBC
  have he:filled (cutM s) C=mateK N:=by
    rw [←touchP N]
    exact constB (hook X ∘ node) (fun i=>hookN X (node i))
  have ht:P0.trace=(P0.rank:ℂ):=trace_rank hP.isIdempotentElem
  have hcap:P0.rank≤Fintype.card (Single N):=Matrix.rank_le_card_width P0
  have h:=actualPortNativeSeaChargePfAll432 P0 C hP s P0.rank ht hcap hc hCr
    (actualPortSparFirstPairExact432 P k U hU X) hBC href
  dsimp only at h
  rw [he] at h
  exact h

theorem actualPortRawFirstNativeBerezinAll432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C:=postC X
    let G:=B0-(1-B0)
    let D:=B0*P0+(1-B0)*(1-P0)
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*G*D))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*G))*
        star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  apply actualPortBerezinPfRelative432
  exact actualPortRawFirstNativePfAll432 P k U hU X
end
end Paper
#print axioms Paper.actualPortRawFirstNativePfAll432
#print axioms Paper.actualPortRawFirstNativeBerezinAll432
