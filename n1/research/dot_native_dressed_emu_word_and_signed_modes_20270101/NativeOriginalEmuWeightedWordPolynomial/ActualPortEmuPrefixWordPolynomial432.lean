import ActualPortEmuOriginalPrefixMarked432
/-! Finite ordered old-source word polynomials. Multiplication
concatenates the actual Emu.nac letter lists and multiplies coefficients;
duplicates are kept. The exact undivided finite beam extends to any
such finite sum, including field-dependent coefficients pointwise.
No analytic estimate for variable coefficients is asserted. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Single N⊕Single N)]

abbrev ActualPortEmuWordTerm432 := ℂ×List YM.CF.Emu.TagT

def actualPortEmuPrefixSigmaWord432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (l:List YM.CF.Emu.TagT):actualPortGrass432 (Single N⊕Single N):=
  actualPortSigmaLinearWord432
    ((l.map (YM.CF.Emu.nac o U t R)).map (actualPortSignedReaderVector432 J))

def actualPortEmuPrefixWordEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (l:List ActualPortEmuWordTerm432):actualPortGrass432 (Single N⊕Single N):=
  (l.map fun v=>v.1 • actualPortEmuPrefixSigmaWord432 J o U t R v.2).sum

def actualPortEmuWordTermMul432(a b:ActualPortEmuWordTerm432):ActualPortEmuWordTerm432:=
  (a.1*b.1,a.2++b.2)

def actualPortEmuWordPolyMul432(a b:List ActualPortEmuWordTerm432):List ActualPortEmuWordTerm432:=
  a.flatMap (fun x=>b.map (actualPortEmuWordTermMul432 x))

theorem actualPortEmuPrefixSigmaWordAppend432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a b:List YM.CF.Emu.TagT):
    actualPortEmuPrefixSigmaWord432 J o U t R (a++b)=
      actualPortEmuPrefixSigmaWord432 J o U t R a*actualPortEmuPrefixSigmaWord432 J o U t R b:=by
  simp [actualPortEmuPrefixSigmaWord432,actualPortSigmaLinearWord432,List.map_append,List.prod_append]

theorem actualPortEmuPrefixWordEvalAppend432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a b:List ActualPortEmuWordTerm432):
    actualPortEmuPrefixWordEval432 J o U t R (a++b)=
      actualPortEmuPrefixWordEval432 J o U t R a+actualPortEmuPrefixWordEval432 J o U t R b:=by
  simp [actualPortEmuPrefixWordEval432,List.map_append,List.sum_append]

theorem actualPortEmuPrefixTermMulEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a:ActualPortEmuWordTerm432)(b:List ActualPortEmuWordTerm432):
    actualPortEmuPrefixWordEval432 J o U t R (b.map (actualPortEmuWordTermMul432 a))=
      (a.1 • actualPortEmuPrefixSigmaWord432 J o U t R a.2)*actualPortEmuPrefixWordEval432 J o U t R b:=by
  induction b with
  | nil=>simp [actualPortEmuPrefixWordEval432]
  | cons v b ih=>
    change ((a.1*v.1) • actualPortEmuPrefixSigmaWord432 J o U t R (a.2++v.2))+
      actualPortEmuPrefixWordEval432 J o U t R (b.map (actualPortEmuWordTermMul432 a))=
      (a.1 • actualPortEmuPrefixSigmaWord432 J o U t R a.2)*
        (v.1 • actualPortEmuPrefixSigmaWord432 J o U t R v.2+actualPortEmuPrefixWordEval432 J o U t R b)
    rw [actualPortEmuPrefixSigmaWordAppend432,ih,mul_add,smul_mul_smul_comm]

theorem actualPortEmuPrefixWordPolyMulEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (a b:List ActualPortEmuWordTerm432):
    actualPortEmuPrefixWordEval432 J o U t R (actualPortEmuWordPolyMul432 a b)=
      actualPortEmuPrefixWordEval432 J o U t R a*actualPortEmuPrefixWordEval432 J o U t R b:=by
  induction a with
  | nil=>simp [actualPortEmuWordPolyMul432,actualPortEmuPrefixWordEval432]
  | cons v a ih=>
    change actualPortEmuPrefixWordEval432 J o U t R
      (b.map (actualPortEmuWordTermMul432 v)++actualPortEmuWordPolyMul432 a b)=
      (v.1 • actualPortEmuPrefixSigmaWord432 J o U t R v.2+actualPortEmuPrefixWordEval432 J o U t R a)*
        actualPortEmuPrefixWordEval432 J o U t R b
    rw [actualPortEmuPrefixWordEvalAppend432,actualPortEmuPrefixTermMulEval432,ih,add_mul]

variable {m B L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalEmuWordPolyBeam432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
    (o:Site (CSide m B))(t:E)(R:ℝ)(l:List ActualPortEmuWordTerm432):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let C:=postC X
    let P0:=spar j firstM U
    let J:=C*cutM s
    actualPortMarkedNativeFiberPoly432 s C P0 (actualPortEmuPrefixWordEval432 J o U t R l)=
      actualPortMarkedNativeFiber432 s C (tickA N) [] *
        (l.map fun v=>v.1*star (YM.CF.Emu.matchF o U t R id v.2 (changeM P U firstM))).sum:=by
  intro N s C P0 J
  induction l with
  | nil=>simp [actualPortEmuPrefixWordEval432,actualPortMarkedNativeFiberPoly432]
  | cons v l ih=>
    have hv:=actualPortOriginalEmuDressedMarkedPrefix432 P k U hU X o t R id v.2
    have hv0:actualPortMarkedNativeFiberPoly432 s C P0 (actualPortEmuPrefixSigmaWord432 J o U t R v.2)=
      actualPortMarkedNativeFiber432 s C (tickA N) [] * star (YM.CF.Emu.matchF o U t R id v.2 (changeM P U firstM)):=by simpa [actualPortEmuPrefixSigmaWord432] using hv
    change actualPortMarkedNativeFiberPoly432 s C P0
      (v.1 • actualPortEmuPrefixSigmaWord432 J o U t R v.2+actualPortEmuPrefixWordEval432 J o U t R l)=_
    simp only [actualPortMarkedNativeFiberPoly432,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
      List.map_cons,List.sum_cons] at hv0 ih ⊢
    rw [hv0,ih]
    ring
end
end Paper
#print axioms Paper.actualPortEmuPrefixSigmaWordAppend432
#print axioms Paper.actualPortEmuPrefixWordEvalAppend432
#print axioms Paper.actualPortEmuPrefixTermMulEval432
#print axioms Paper.actualPortEmuPrefixWordPolyMulEval432
#print axioms Paper.actualPortOriginalEmuWordPolyBeam432
