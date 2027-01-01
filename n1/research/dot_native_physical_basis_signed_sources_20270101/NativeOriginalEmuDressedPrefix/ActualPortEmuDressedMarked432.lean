import ActualPortEmuDressedSourceLight432
import ActualPortOriginalMarkedSignedReader432
/-! Exact native source-body comparison with Emu.Law.zoneA/matchF:
same literal physical doubled path, AP wind, matter color matrix,
gain scale, signed Reader0, ordered creed word and actual changeM.
Original Emu.Law name coimport is a separate (large) closure. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {α:Type*}{N:Side}

def actualPortEmuReaders432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:α→Cover×ActualPortEmuWingLight432)(l:List α):List (Bool×Ket (Single N)):=
  l.map (fun x=>actualPortEmuNac432 o U t R (z x))

def actualPortEmuZone432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:α→Cover×ActualPortEmuWingLight432)(l:List α):FC (Single N):=
  ((actualPortEmuReaders432 o U t R z l).map (fun v=>creed v.1 v.2)).prod

def actualPortEmuMatch432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:α→Cover×ActualPortEmuWingLight432)(l:List α)(q:Wave (Single N)):ℂ:=
  inner ℂ (mateK N) (acts (actualPortEmuZone432 o U t R z l) q)

theorem actualPortEmuReadersKey432(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (z:α→Cover×ActualPortEmuWingLight432)(l:List α):
    ∀v∈actualPortEmuReaders432 o U t R z l,acts (tickA N) v.2=if v.1 then 0 else v.2:=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  exact actualPortEmuNacKey432 o U t R (z x)

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalEmuDressedMarked432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (o:Site (CSide m B))(t:E)(R:ℝ)(z:α→Cover×ActualPortEmuWingLight432)(l:List α):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let P0:=spar j firstM U
    let C:=postC X
    let vs:=actualPortEmuReaders432 o U t R z l
    actualPortMarkedNativeFiberPoly432 s C P0
      (actualPortSigmaLinearWord432 (vs.map (actualPortSignedReaderVector432 (C*cutM s))))=
      actualPortMarkedNativeFiber432 s C (tickA N) []*star
        (actualPortEmuMatch432 o U t R z l (changeM P U firstM)):=by
  intro N s P0 C vs
  have hkey:∀v∈vs,acts (tickA N) v.2=if v.1 then 0 else v.2:=
    actualPortEmuReadersKey432 o U t R z l
  exact actualPortOriginalMarkedSignedReader432 P k U hU X vs hkey

end
end Paper
#print axioms Paper.actualPortEmuReadersKey432
#print axioms Paper.actualPortOriginalEmuDressedMarked432
