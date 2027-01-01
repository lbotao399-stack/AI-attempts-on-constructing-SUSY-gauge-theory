import ActualPortOriginalMarkedNativeFiber432
import ActualPortMarkedSignedReader432
/-! Original Elys and actual old reader operator `creed` on already
signed Reader0 source vectors. This is the precise finite-word law
under the literal original KeyT cut support. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalMarkedSignedReader432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (vs:List (Bool×Ket (Single (CSide m B))))
    (hv:∀v∈vs,acts (tickA (CSide m B)) v.2=if v.1 then 0 else v.2):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let P0:=spar j firstM U
    let C:=postC X
    actualPortMarkedNativeFiberPoly432 s C P0 (actualPortSigmaLinearWord432
      (vs.map (actualPortSignedReaderVector432 (C*cutM s))))=
      actualPortMarkedNativeFiber432 s C (tickA N) []*star (inner ℂ (mateK N)
        (acts (vs.map fun v=>creed v.1 v.2).prod (changeM P U firstM))):=by
  intro N s P0 C
  have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hU0:C*star C=1:=(LxxX X).2
  have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
  have hB0:=actualPortMarkedComplementCommute432 s C hB
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hc hCr hU0 hB0
  have hJr:cc (C*cutM s)=C*cutM s:=by rw [cc_mul,hCr,cut_real]
  have hcut:cutM sᶜ=tickA N:=by unfold s;rw [compl_compl,←touchP]
  have hv0:∀v∈vs,acts (cutM sᶜ) v.2=if v.1 then 0 else v.2:=by
    rw [hcut];exact hv
  have h:=actualPortOriginalMarkedNativeFiber432 P k U hU X
    (vs.map (actualPortSignedReaderVector432 (C*cutM s)))
  change actualPortMarkedNativeFiberPoly432 s C P0 (actualPortSigmaLinearWord432
    (vs.map (actualPortSignedReaderVector432 (C*cutM s))))=
    actualPortMarkedNativeFiber432 s C (tickA N) []*star (inner ℂ (mateK N)
      (acts (actualPortNativeReaderAntiWord432 s (C*cutM s)
        (vs.map (actualPortSignedReaderVector432 (C*cutM s)))) (changeM P U firstM))) at h
  rw [actualPortSignedReaderWord432 s (C*cutM s) hJ hJr hSq hRight vs hv0] at h
  exact h
end
end Paper
#print axioms Paper.actualPortOriginalMarkedSignedReader432
