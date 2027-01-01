import ActualPortEmuPhysicalPreTerms432
import ActualPortRootedMarkedEmpty432
/-! The actual original physical PRE-sigma reader is a finite sum of
literal original-name Emu.matchF source words, under one fixed scale.
No ordinary −6 contact is inserted again. The coefficients (including
actual inverse matter) depend on the SAME raw U and are retained
pointwise. The source-cover choice is canonical for the target site. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000

def actualPortEmuCanonicalCover432 {N:Side}(o x:Site N):Cover:=natural x-natural o

theorem actualPortEmuCanonicalEndpoint432 {N:Side}(o x:Site N):
    o+wrap N (actualPortEmuCanonicalCover432 o x)=x:=by
  unfold actualPortEmuCanonicalCover432
  rw [map_sub,nat_true,nat_true]
  abel

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortEmuReaderScale432(o:Site (CSide m B))(R:ℝ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  (w.map fun a=>actualPortEmuPreFieldScale432 o (actualPortEmuCanonicalCover432 o a.1) R a.2).prod

theorem actualPortEmuReaderScaleNonzero432(o:Site (CSide m B))(R:ℝ)(hR:0<R)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuReaderScale432 o R w≠0:=by
  induction w with
  | nil=>simp [actualPortEmuReaderScale432]
  | cons a w ih=>simp [actualPortEmuReaderScale432,
      actualPortEmuPreFieldScaleNonzero432 o (actualPortEmuCanonicalCover432 o a.1) R hR a.2,
      show (w.map fun a=>actualPortEmuPreFieldScale432 o (actualPortEmuCanonicalCover432 o a.1) R a.2).prod≠0 from ih]

def actualPortEmuReaderTerms432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):List ActualPortEmuWordTerm432:=
  actualPortEmuPhysicalPreWholeTerms432 X o U t R
    (fun a=>actualPortEmuCanonicalCover432 o a.1) ord Prod.snd Z w

def actualPortEmuReaderTermSum432(P:Grasp Y B e)(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):ℂ:=
  ((actualPortEmuReaderTerms432 X o U t R ord Z w).map fun v=>
    v.1*star (YM.CF.Emu.matchF o U t R id v.2 (changeM P U firstM))).sum

theorem actualPortOriginalPhysicalReaderDressed432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (o:Site (CSide m B))(U:Skin m B)(hU:Guard U e)(t:E)(R:ℝ)(hR:0≤R)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuReaderScale432 o R w * actualPortOriginalPhysicalMarkedReader432 P X U Z w=
      actualPortEmuReaderTermSum432 P X o U t R ord Z w:=by
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let C:=postC X
  let P0:=spar j firstM U
  let J:=C*cutM s
  let z:Site N×ActualPortFieldLight432→Cover:=fun a=>actualPortEmuCanonicalCover432 o a.1
  let scale:=actualPortEmuReaderScale432 o R w
  let O:=actualPortPhysicalToOriginalSigma432 N
    (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z w)
  let terms:=actualPortEmuReaderTerms432 X o U t R ord Z w
  let ref:=actualPortMarkedNativeFiber432 s C (tickA N) []
  have hcut:cutM sᶜ=tickA N:=by unfold s;rw [compl_compl,←touchP]
  have href:ref≠0:=by
    unfold ref
    rw [←hcut]
    apply actualPortNativeMarkedReferenceNonzero432
    · exact starC (hook X ∘ node) (fun i=>hookN X (node i))
    · exact actualPortPostCReal432 N X
    · exact LxxX X
    · simpa only [s,compl_compl] using stoneQ X
  have hmap:(w.map fun a=>(o+wrap N (z a),a.2))=w:=by
    induction w with
    | nil=>rfl
    | cons a l ih=>
      simp [z,ih]
      exact Prod.ext (actualPortEmuCanonicalEndpoint432 o a.1) rfl
  have he:=actualPortEmuPhysicalPreWholeTermsEval432 X o U t R z ord Prod.snd Z w
  have hw:=actualPortEmuPhysicalPreWholeWord432 X o U t R hR z ord Prod.snd Z hZ w
  change (w.map fun i=>∑g,Z i.2 g • actualPortPhysicalPreDressedField432 X o U t R (z i) (ord i) g).prod=
    (w.map fun a=>actualPortEmuPreFieldScale432 o (z a) R a.2).prod •
      actualPortPhysicalToOriginalSigma432 N
        (actualPortPhysicalPreSigmaWord432 (actualPortNativeGaugeField432 U) Z (w.map fun a=>(o+wrap N (z a),a.2))) at hw
  rw [hmap] at hw
  change _=scale•O at hw
  change actualPortEmuPrefixWordEval432 J o U t R terms=
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
      (w.map fun i=>∑g,Z i.2 g • actualPortPhysicalPreDressedField432 X o U t R (z i) (ord i) g).prod at he
  rw [hw,map_smul] at he
  have hbeam:=actualPortOriginalEmuWordPolyBeam432 P k U hU X o t R terms
  change actualPortMarkedNativeFiberPoly432 s C P0 (actualPortEmuPrefixWordEval432 J o U t R terms)=
    ref*actualPortEmuReaderTermSum432 P X o U t R ord Z w at hbeam
  rw [he] at hbeam
  have hmark:=actualPortOriginalMarkedPolynomial432 P k U hU X O
  change actualPortMarkedNativeFiberPoly432 s C P0
    (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N)) O)=
    ref*actualPortOriginalPhysicalMarkedReader432 P X U Z w at hmark
  have hs:actualPortMarkedNativeFiberPoly432 s C P0
      (scale • ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N)) O)=
    scale * actualPortMarkedNativeFiberPoly432 s C P0
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N)) O):=by
    simp [actualPortMarkedNativeFiberPoly432,mul_smul_comm,map_smul,smul_eq_mul]
  rw [hs,hmark] at hbeam
  apply mul_left_cancel₀ href
  calc _=scale*(ref*actualPortOriginalPhysicalMarkedReader432 P X U Z w):=by
         change ref*(scale*actualPortOriginalPhysicalMarkedReader432 P X U Z w)=_
         ring
       _=_:=hbeam

end
end Paper
#print axioms Paper.actualPortEmuCanonicalEndpoint432
#print axioms Paper.actualPortEmuReaderScaleNonzero432
#print axioms Paper.actualPortOriginalPhysicalReaderDressed432
