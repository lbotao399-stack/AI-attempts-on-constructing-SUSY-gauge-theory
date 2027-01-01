import ActualPortEmuOriginalPrefixMarked432
/-! Exact original source-prefix wall subtraction for arbitrary
complex old expectation x. The target coefficient is star x because
the native marked beam is conjugated. The physical -6 is a real
specialization, not a hidden sign change. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

theorem actualPortMarkedNativeFiberSubScalar432 {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
    (s:Finset n)(C P:Op n)(O:actualPortGrass432 (n⊕n))(c:ℂ):
    actualPortMarkedNativeFiberPoly432 s C P (O-c•1)=
      actualPortMarkedNativeFiberPoly432 s C P O-c*actualPortMarkedNativeFiberPoly432 s C P 1:=by
  simp only [actualPortMarkedNativeFiberPoly432,mul_sub,mul_smul_comm,map_sub,map_smul,mul_one,smul_eq_mul]

variable {α:Type*}{B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalEmuDressedWallPrefix432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (o:Site (CSide m B))(t:E)(R:ℝ)(z:α→YM.CF.Emu.TagT)(l:List α)(x:ℂ):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let P0:=spar j firstM U
    let C:=postC X
    let vs:=l.map (fun q=>YM.CF.Emu.nac o U t R (z q))
    actualPortMarkedNativeFiberPoly432 s C P0
      (actualPortSigmaLinearWord432 (vs.map (actualPortSignedReaderVector432 (C*cutM s)))-star x•1)=
      actualPortMarkedNativeFiber432 s C (tickA N) []*star
        (YM.CF.Emu.wall o U t R z l (changeM P U firstM) x):=by
  intro N s P0 C vs
  have hm:=actualPortOriginalEmuDressedMarkedPrefix432 P k U hU X o t R z l
  have h0:=actualPortOriginalEmuDressedMarkedPrefix432 P k U hU X o t R z []
  have h0':actualPortMarkedNativeFiberPoly432 s C P0 1=
    actualPortMarkedNativeFiber432 s C (tickA N) []*star (inner ℂ (mateK N) (changeM P U firstM)):=by
    simpa [actualPortSigmaLinearWord432,YM.CF.Emu.matchF,YM.CF.Emu.zoneA,YM.CF.Emu.train,rollC,act_one] using h0
  rw [actualPortMarkedNativeFiberSubScalar432,hm,h0',YM.CF.Emu.wall,star_sub,star_mul']
  ring
end
end Paper
#print axioms Paper.actualPortMarkedNativeFiberSubScalar432
#print axioms Paper.actualPortOriginalEmuDressedWallPrefix432
