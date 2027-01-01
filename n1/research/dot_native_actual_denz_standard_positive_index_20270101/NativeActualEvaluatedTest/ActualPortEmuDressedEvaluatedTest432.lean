import ActualPortRootedEmuDressedReader432
/-! Literal old Fock test for the physical weighted dressed word. The
coefficients are conjugated because the actual physical reader is the
conjugate of the old Fock beam. The AP seam factor appears exactly once. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def actualPortEmuDressedTestTerms432 {N:Side}(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (terms:List ActualPortEmuWordTerm432):FC (Single N):=
  (terms.map fun v=>star v.1 • YM.CF.Emu.zoneA o U t R id v.2).sum

theorem actualPortEmuDressedTestTermsBeam432 {N:Side}(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)
    (terms:List ActualPortEmuWordTerm432)(q:Wave (Single N)):
    star (inner ℂ (mateK N) (acts (actualPortEmuDressedTestTerms432 o U t R terms) q))=
      (terms.map fun v=>v.1*star (YM.CF.Emu.matchF o U t R id v.2 q)).sum:=by
  induction terms with
  | nil=>simp [actualPortEmuDressedTestTerms432,act_zero]
  | cons v l ih=>
    change star (inner ℂ (mateK N) (acts (star v.1 • YM.CF.Emu.zoneA o U t R id v.2+
      actualPortEmuDressedTestTerms432 o U t R l) q))=_
    rw [act_add,inner_add_right,star_add,ih,act_smul,inner_smul_right,star_mul,star_star]
    simp only [List.map_cons,List.sum_cons,YM.CF.Emu.matchF]
    rw [mul_comm (star (inner ℂ (mateK N) (acts (YM.CF.Emu.zoneA o U t R id v.2) q))) v.1]

variable {B m:Side}

def actualPortEmuDressedEvaluatedTest432(X:Sheen m B)(o:Site (CSide m B))(t:E)(R:ℝ)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    Skin m B→FC (Single (CSide m B)):=fun U=>
  star ((w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod) •
    actualPortEmuDressedTestTerms432 o U t R (actualPortEmuReaderTerms432 X o U t R ord Z w)

theorem actualPortEmuDressedEvaluatedTestBeam432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432))(q:Wave (Single (CSide m B))):
    star (inner ℂ (mateK (CSide m B)) (acts (actualPortEmuDressedEvaluatedTest432 X o t R ord d Z w U) q))=
      (w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod *
        ((actualPortEmuReaderTerms432 X o U t R ord Z w).map fun v=>v.1*star (YM.CF.Emu.matchF o U t R id v.2 q)).sum:=by
  unfold actualPortEmuDressedEvaluatedTest432
  rw [act_smul,inner_smul_right,star_mul,star_star,actualPortEmuDressedTestTermsBeam432,mul_comm]
end
end Paper
#print axioms Paper.actualPortEmuDressedTestTermsBeam432
#print axioms Paper.actualPortEmuDressedEvaluatedTestBeam432
