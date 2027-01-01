import ActualPortEmuPrefixWordPolynomial432
/-! Exact finite list linear operations for original Emu word terms. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip Matrix Finset
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Single N⊕Single N)]{I:Type*}

def actualPortEmuWordPolyScale432(c:ℂ)(l:List ActualPortEmuWordTerm432):List ActualPortEmuWordTerm432:=
  l.map (fun a=>(c*a.1,a.2))

theorem actualPortEmuPrefixWordPolyScaleEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (c:ℂ)(l:List ActualPortEmuWordTerm432):
    actualPortEmuPrefixWordEval432 J o U t R (actualPortEmuWordPolyScale432 c l)=
      c•actualPortEmuPrefixWordEval432 J o U t R l:=by
  induction l with
  | nil=>simp [actualPortEmuPrefixWordEval432,actualPortEmuWordPolyScale432]
  | cons a l ih=>
    change (c*a.1) • actualPortEmuPrefixSigmaWord432 J o U t R a.2+
      actualPortEmuPrefixWordEval432 J o U t R (actualPortEmuWordPolyScale432 c l)=
      c • (a.1 • actualPortEmuPrefixSigmaWord432 J o U t R a.2+
        actualPortEmuPrefixWordEval432 J o U t R l)
    rw [ih,smul_add,smul_smul]

theorem actualPortEmuPrefixWordFlatMapEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (l:List I)(F:I→List ActualPortEmuWordTerm432):
    actualPortEmuPrefixWordEval432 J o U t R (l.flatMap F)=
      (l.map fun i=>actualPortEmuPrefixWordEval432 J o U t R (F i)).sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change actualPortEmuPrefixWordEval432 J o U t R (F a++l.flatMap F)=_
    rw [actualPortEmuPrefixWordEvalAppend432,ih] <;> rfl

theorem actualPortEmuPrefixWordConstEval432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(c:ℂ):
    actualPortEmuPrefixWordEval432 J o U t R [(c,[])]=c•1:=by
  simp [actualPortEmuPrefixWordEval432,actualPortEmuPrefixSigmaWord432,actualPortSigmaLinearWord432]
end
end Paper
#print axioms Paper.actualPortEmuPrefixWordPolyScaleEval432
#print axioms Paper.actualPortEmuPrefixWordFlatMapEval432
#print axioms Paper.actualPortEmuPrefixWordConstEval432
