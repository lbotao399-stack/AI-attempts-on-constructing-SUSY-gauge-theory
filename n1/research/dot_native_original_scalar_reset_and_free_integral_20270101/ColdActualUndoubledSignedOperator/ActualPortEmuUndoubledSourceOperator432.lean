import ActualPortEmuDressedEvaluatedTest432
/-! The literal old source word is an operator (not only a beam).
The undoubled sigma exterior polynomial maps injectively into the
auxiliary sigma+lambda algebra. Its conjugated CAR image is exactly
the ordered actual Emu.zoneA operator, with the original signed nac. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def actualPortSigmaLinearRetract432 {n:Type*}:((n⊕n)→ℂ)→ₗ[ℂ](n→ℂ) where
  toFun v:=fun i=>v (Sum.inl i)
  map_add' a b:=rfl
  map_smul' c a:=rfl

theorem actualPortSigmaEmbInjective432 {n:Type*}:
    Function.Injective (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n))) :=by
  apply ExteriorAlgebra.map_injective
  refine ⟨actualPortSigmaLinearRetract432,?_⟩
  ext v i
  rfl

variable {N:Side}[LinearOrder (Single N⊕Single N)]

def actualPortEmuUndoubledSigmaWord432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (l:List YM.CF.Emu.TagT):actualPortGrass432 (Single N):=
  (((l.map (YM.CF.Emu.nac o U t R)).map (actualPortSignedReaderVector432 J)).map (ExteriorAlgebra.ι ℂ)).prod

def actualPortEmuUndoubledWordEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (terms:List ActualPortEmuWordTerm432):actualPortGrass432 (Single N):=
  (terms.map fun v=>v.1 • actualPortEmuUndoubledSigmaWord432 J o U t R v.2).sum

theorem actualPortEmuUndoubledWordEmb432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (l:List YM.CF.Emu.TagT):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
      (actualPortEmuUndoubledSigmaWord432 J o U t R l)=actualPortEmuPrefixSigmaWord432 J o U t R l:=by
  exact actualPortSigmaEmbWord432 ((l.map (YM.CF.Emu.nac o U t R)).map (actualPortSignedReaderVector432 J))

theorem actualPortEmuUndoubledEvalEmb432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (terms:List ActualPortEmuWordTerm432):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
      (actualPortEmuUndoubledWordEval432 J o U t R terms)=actualPortEmuPrefixWordEval432 J o U t R terms:=by
  induction terms with
  | nil=>simp [actualPortEmuUndoubledWordEval432,actualPortEmuPrefixWordEval432]
  | cons a l ih=>
    change ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
      (a.1 • actualPortEmuUndoubledSigmaWord432 J o U t R a.2+actualPortEmuUndoubledWordEval432 J o U t R l)=_
    rw [map_add,map_smul,actualPortEmuUndoubledWordEmb432,ih]
    rfl

theorem actualPortEmuUndoubledWordOperator432(s:Finset (Single N))(J:Op (Single N))
    (hJ:Jᵀ= -J)(hJr:cc J=J)(hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)
    (hcut:cutM sᶜ=tickA N)(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(l:List YM.CF.Emu.TagT):
    cc (actualPortNativeReaderAlg432 s J hSupport (actualPortEmuUndoubledSigmaWord432 J o U t R l))=
      YM.CF.Emu.zoneA o U t R id l:=by
  unfold actualPortEmuUndoubledSigmaWord432
  rw [actualPortNativeReaderAlgAntiWord432 s J hSupport hJr,
    actualPortSignedReaderWord432 s J hJ hJr hSq hSupport]
  · simp [YM.CF.Emu.zoneA,YM.CF.Emu.train,YM.CF.Flare.ton,rollC,List.map_map] <;> rfl
  · intro v hv
    rw [hcut]
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
    exact YM.CF.Emu.nac_k o U t R a

theorem actualPortEmuUndoubledEvalOperator432(s:Finset (Single N))(J:Op (Single N))
    (hJ:Jᵀ= -J)(hJr:cc J=J)(hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)
    (hcut:cutM sᶜ=tickA N)(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(terms:List ActualPortEmuWordTerm432):
    cc (actualPortNativeReaderAlg432 s J hSupport (actualPortEmuUndoubledWordEval432 J o U t R terms))=
      actualPortEmuDressedTestTerms432 o U t R terms:=by
  induction terms with
  | nil=>simp [actualPortEmuUndoubledWordEval432,actualPortEmuDressedTestTerms432,cc_zero]
  | cons a l ih=>
    change cc (actualPortNativeReaderAlg432 s J hSupport
      (a.1 • actualPortEmuUndoubledSigmaWord432 J o U t R a.2+actualPortEmuUndoubledWordEval432 J o U t R l))=_
    rw [map_add,map_smul,cc_add,cc_smul,
      actualPortEmuUndoubledWordOperator432 s J hJ hJr hSq hSupport hcut,ih]
    rfl
end
end Paper
#print axioms Paper.actualPortSigmaEmbInjective432
#print axioms Paper.actualPortEmuUndoubledWordEmb432
#print axioms Paper.actualPortEmuUndoubledEvalEmb432
#print axioms Paper.actualPortEmuUndoubledWordOperator432
#print axioms Paper.actualPortEmuUndoubledEvalOperator432
