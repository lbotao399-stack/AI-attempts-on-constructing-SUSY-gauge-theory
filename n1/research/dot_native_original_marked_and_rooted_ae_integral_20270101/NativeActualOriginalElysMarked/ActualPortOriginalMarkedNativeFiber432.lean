import ActualPortOriginalChangeMFirstFilled432
import ActualPortMarkedFinalCore432
/-! Original Elys first-male receiver of the exact all-charge finite
native marked fiber. The same `spar`, `tickA`, `postC`, `mateK` and
`changeM` of the original physical source appear. Rank is extracted
from the actual spectral projection, not an equal-rank assumption. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

-- Arbitrary order on the doubled finite coordinate space is sufficient;
-- the same orientation is used in the reference and marked law.
theorem actualPortOriginalMarkedNativeFiber432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (vs:List (Single (CSide m B)→ℂ)):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let P0:=spar j firstM U
    let C:=postC X
    actualPortMarkedNativeFiberPoly432 s C P0 (actualPortSigmaLinearWord432 vs)=
      actualPortMarkedNativeFiber432 s C (tickA N) []*
      star (inner ℂ (mateK N) (acts (actualPortNativeReaderAntiWord432 s (C*cutM s) vs) (changeM P U firstM))):=by
  intro N s P0 C
  have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hU0:C*star C=1:=(LxxX X).2
  have hP:IsStarProjection P0:=frame_first P.topB P.baseY (P.couture k firstM) hU
  have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
  have hPC:P0*C=C*cc P0:=actualPortSparFirstPairExact432 P k U hU X
  have href:‖pf C sᶜ‖=1:=pf_unit sᶜ ⟨C,LxxX X⟩ hc hB
  obtain ⟨V,t,ht⟩:=spot_projection P0 hP
  have hr:P0.trace=(t.card:ℂ):=by rw [ht,trace_twist,trace_cut]
  have h:=actualPortMarkedComplexWords432 s C P0 t.card hc hCr hU0 hB hP hPC hr (card_le_univ _) href [] vs
  have hB0:cutM sᶜ=tickA N:=by unfold s;rw [compl_compl,←touchP]
  have hR:filled (cutM sᶜ) C=mateK N:=by rw [hB0];exact constB (hook X ∘ node) (fun i=>hookN X (node i))
  have hR0:filled (tickA N) C=mateK N:=constB (hook X ∘ node) (fun i=>hookN X (node i))
  have hM:filled P0 C=changeM P U firstM:=(actualPortOriginalStartFilled432 P k U hU X).symm
  simpa [actualPortGrassWord432,actualPortNativeFourierWord432,hB0,hR,hR0,hM] using h
end
end Paper
#print axioms Paper.actualPortOriginalMarkedNativeFiber432
