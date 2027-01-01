import ActualPortEmuDressedGeneratorTerms432
import ActualPortEmuPhysicalPreWord432
import ActualPortEmuWordPolynomialLinear432
/-! Explicit finite original Emu.TagT terms for the exact PRE-sigma
polynomial of the actual native reader. No ordinary −6 contact is
inserted a second time. Actual original physical local coefficients,
literal path labels, and ordered term-list products are retained. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}{α:Type*}

def actualPortEmuPreWordPolySum432 {I:Type*}[Fintype I](F:I→List ActualPortEmuWordTerm432):List ActualPortEmuWordTerm432:=
  (Finset.univ:Finset I).toList.flatMap F

theorem actualPortEmuPrefixPreWordPolySumEval432 {N:Side}[LinearOrder (Single N⊕Single N)]{I:Type*}[Fintype I]
    (J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(F:I→List ActualPortEmuWordTerm432):
    actualPortEmuPrefixWordEval432 J o U t R (actualPortEmuPreWordPolySum432 F)=
      ∑i,actualPortEmuPrefixWordEval432 J o U t R (F i):=by
  unfold actualPortEmuPreWordPolySum432
  rw [actualPortEmuPrefixWordFlatMapEval432,Finset.sum_map_toList]

def actualPortPhysicalPreDressedGenTerms432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(c:Fin 3)(ord:Lattice.Order):List ActualPortEmuWordTerm432:=
  actualPortEmuPreWordPolySum432 fun a:Fin 3=>
    actualPortEmuWordPolyScale432 (actualPortAdjointLightMajoranaIntertwiner432 c a)
      (actualPortOriginalDressedTargetGenTerms432 X o U t R z b (0,a) ord)

theorem actualPortPhysicalPreDressedGenTermsEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(b:SpinIdx)(c:Fin 3)(ord:Lattice.Order)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    actualPortEmuPrefixWordEval432 J o U t R (actualPortPhysicalPreDressedGenTerms432 X o U t R z b c ord)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
        (actualPortPhysicalPreDressedGen432 X o U t R z b c ord):=by
  intro N J
  unfold actualPortPhysicalPreDressedGenTerms432 actualPortPhysicalPreDressedGen432
  rw [actualPortEmuPrefixPreWordPolySumEval432]
  simp only [actualPortEmuPrefixWordPolyScaleEval432,map_sum,map_smul]
  apply sum_congr rfl
  intro a ha
  have h:=actualPortOriginalDressedTargetGenTermsEval432 X o U t R z b (0,a) ord
  change actualPortEmuPrefixWordEval432 J o U t R (actualPortOriginalDressedTargetGenTerms432 X o U t R z b (0,a) ord)=_ at h
  rw [h]

def actualPortPhysicalPreDressedFieldTerms432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order):ActualPortFieldLight432→List ActualPortEmuWordTerm432
  | .strength rho sigma b=>actualPortEmuPreWordPolySum432 fun a:Fin 3=>
    actualPortEmuWordPolyScale432
      (actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 U) (o+wrap (CSide m B) z) rho sigma a)
      (actualPortPhysicalPreDressedGenTerms432 X o U t R z b a ord)
  | .bilinear upper=>
    actualPortEmuPreWordPolySum432 fun i:SpinIdx×SpinIdx×Fin 3=>
      actualPortEmuWordPolyScale432 (actualPortBilinearSpin432 upper i.1 i.2.1)
        (actualPortEmuWordPolyMul432
          (actualPortPhysicalPreDressedGenTerms432 X o U t R z i.1 i.2.2 ord)
          (actualPortPhysicalPreDressedGenTerms432 X o U t R z i.2.1 i.2.2 ord))

theorem actualPortPhysicalPreDressedFieldTermsEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order)(f:ActualPortFieldLight432)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    actualPortEmuPrefixWordEval432 J o U t R (actualPortPhysicalPreDressedFieldTerms432 X o U t R z ord f)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
        (actualPortPhysicalPreDressedField432 X o U t R z ord f):=by
  intro N J
  cases f with
  | strength rho sigma b=>
    simp only [actualPortPhysicalPreDressedFieldTerms432,actualPortPhysicalPreDressedField432,
      actualPortEmuPrefixPreWordPolySumEval432,actualPortEmuPrefixWordPolyScaleEval432,
      map_sum,map_smul]
    apply sum_congr rfl
    intro x hx
    have h:=actualPortPhysicalPreDressedGenTermsEval432 X o U t R z b x ord
    change actualPortEmuPrefixWordEval432 J o U t R (actualPortPhysicalPreDressedGenTerms432 X o U t R z b x ord)=_ at h
    rw [h]
  | bilinear upper=>
    simp only [actualPortPhysicalPreDressedFieldTerms432,actualPortPhysicalPreDressedField432,
      actualPortEmuPrefixPreWordPolySumEval432,actualPortEmuPrefixWordPolyScaleEval432,
      actualPortEmuPrefixWordPolyMulEval432,
      Fintype.sum_prod_type,map_sum,map_smul,map_mul]
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro x hx
    have h1:=actualPortPhysicalPreDressedGenTermsEval432 X o U t R z b x ord
    have h2:=actualPortPhysicalPreDressedGenTermsEval432 X o U t R z c x ord
    change actualPortEmuPrefixWordEval432 J o U t R (actualPortPhysicalPreDressedGenTerms432 X o U t R z b x ord)=_ at h1
    change actualPortEmuPrefixWordEval432 J o U t R (actualPortPhysicalPreDressedGenTerms432 X o U t R z c x ord)=_ at h2
    rw [h1,h2]

def actualPortEmuPhysicalPreMixedTerms432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (f:ActualPortFieldLight432):List ActualPortEmuWordTerm432:=
  actualPortEmuPreWordPolySum432 fun g:ActualPortFieldLight432=>
    actualPortEmuWordPolyScale432 (Z f g)
      (actualPortPhysicalPreDressedFieldTerms432 X o U t R z ord g)

def actualPortEmuPhysicalPreWholeTerms432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:α→Cover)(ord:α→Lattice.Order)(f:α→ActualPortFieldLight432)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):List α→List ActualPortEmuWordTerm432
  | []=>[(1,[])]
  | i::l=>actualPortEmuWordPolyMul432 (actualPortEmuPhysicalPreMixedTerms432 X o U t R (z i) (ord i) Z (f i))
    (actualPortEmuPhysicalPreWholeTerms432 X o U t R z ord f Z l)

theorem actualPortEmuPhysicalPreMixedTermsEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:Cover)(ord:Lattice.Order)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (f:ActualPortFieldLight432)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    actualPortEmuPrefixWordEval432 J o U t R (actualPortEmuPhysicalPreMixedTerms432 X o U t R z ord Z f)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
        (∑g,Z f g • actualPortPhysicalPreDressedField432 X o U t R z ord g):=by
  intro N J
  simp only [actualPortEmuPhysicalPreMixedTerms432,actualPortEmuPrefixPreWordPolySumEval432,
    actualPortEmuPrefixWordPolyScaleEval432,map_sum,map_smul]
  apply sum_congr rfl
  intro x hx
  have h:=actualPortPhysicalPreDressedFieldTermsEval432 X o U t R z ord x
  change actualPortEmuPrefixWordEval432 J o U t R (actualPortPhysicalPreDressedFieldTerms432 X o U t R z ord x)=_ at h
  rw [h]

theorem actualPortEmuPhysicalPreWholeTermsEval432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)(R:ℝ)
    (z:α→Cover)(ord:α→Lattice.Order)(f:α→ActualPortFieldLight432)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(l:List α)
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    actualPortEmuPrefixWordEval432 J o U t R (actualPortEmuPhysicalPreWholeTerms432 X o U t R z ord f Z l)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N))
        (l.map fun i=>∑g,Z (f i) g • actualPortPhysicalPreDressedField432 X o U t R (z i) (ord i) g).prod:=by
  intro N J
  induction l with
  | nil=>simp [actualPortEmuPhysicalPreWholeTerms432,actualPortEmuPrefixWordConstEval432]
  | cons i l ih=>
    rw [actualPortEmuPhysicalPreWholeTerms432,actualPortEmuPrefixWordPolyMulEval432,ih,
      actualPortEmuPhysicalPreMixedTermsEval432]
    simp [List.map_cons,List.prod_cons,map_mul]
end
end Paper
#print axioms Paper.actualPortEmuPrefixPreWordPolySumEval432
#print axioms Paper.actualPortPhysicalPreDressedGenTermsEval432
#print axioms Paper.actualPortPhysicalPreDressedFieldTermsEval432
#print axioms Paper.actualPortEmuPhysicalPreMixedTermsEval432
#print axioms Paper.actualPortEmuPhysicalPreWholeTermsEval432
