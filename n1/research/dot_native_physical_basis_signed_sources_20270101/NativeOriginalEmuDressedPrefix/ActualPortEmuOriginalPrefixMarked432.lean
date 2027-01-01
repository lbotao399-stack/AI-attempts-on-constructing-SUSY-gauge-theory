import ActualPortEmuOriginalPrefix432
import ActualPortOriginalMarkedSignedReader432
/-! Original-name declaration-prefix receiver. The named Emu.nac,
zoneA and matchF bodies were extracted verbatim from their pinned
original source files, with their actual native physical inputs.
This is not an import of the full large Emu.Law closure. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {α:Type*}{N:Side}

def actualPortEmuOriginalToLight432(a:YM.CF.Emu.TagT):Cover×ActualPortEmuWingLight432:=
  (a.1,⟨a.2.a,a.2.x,a.2.ord⟩)

theorem actualPortEmuOriginalNacLight432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(a:YM.CF.Emu.TagT):
    YM.CF.Emu.nac o U t R a=actualPortEmuNac432 o U t R (actualPortEmuOriginalToLight432 a):=rfl

theorem actualPortEmuOriginalSigmaEndpoint432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a:YM.CF.Emu.TagT):
    actualPortSignedReaderVector432 J (YM.CF.Emu.nac o U t R a)=
      actualPortEmuSigmaEndpoint432 J o U t R (actualPortEmuOriginalToLight432 a):=by
  rw [actualPortEmuOriginalNacLight432,actualPortEmuSigmaEndpointExact432]

theorem actualPortEmuOriginalZoneWord432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:α→YM.CF.Emu.TagT)(l:List α):
    YM.CF.Emu.zoneA o U t R z l=
      ((l.map fun x=>YM.CF.Emu.nac o U t R (z x)).map fun v=>creed v.1 v.2).prod:=rfl

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalEmuDressedMarkedPrefix432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (o:Site (CSide m B))(t:E)(R:ℝ)(z:α→YM.CF.Emu.TagT)(l:List α):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let P0:=spar j firstM U
    let C:=postC X
    let vs:=l.map (fun x=>YM.CF.Emu.nac o U t R (z x))
    actualPortMarkedNativeFiberPoly432 s C P0
      (actualPortSigmaLinearWord432 (vs.map (actualPortSignedReaderVector432 (C*cutM s))))=
      actualPortMarkedNativeFiber432 s C (tickA N) []*star
        (YM.CF.Emu.matchF o U t R z l (changeM P U firstM)):=by
  intro N s P0 C vs
  have hkey:∀v∈vs,acts (tickA N) v.2=if v.1 then 0 else v.2:=by
    intro v hv
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
    exact YM.CF.Emu.nac_k o U t R (z x)
  have h:=actualPortOriginalMarkedSignedReader432 P k U hU X vs hkey
  exact h
end
end Paper
#print axioms Paper.actualPortEmuOriginalNacLight432
#print axioms Paper.actualPortEmuOriginalSigmaEndpoint432
#print axioms Paper.actualPortEmuOriginalZoneWord432
#print axioms Paper.actualPortOriginalEmuDressedMarkedPrefix432
