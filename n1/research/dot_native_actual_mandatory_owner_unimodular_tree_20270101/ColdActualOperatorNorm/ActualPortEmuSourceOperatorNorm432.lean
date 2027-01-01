import ActualPortEmuDressedActualLocalOperator432
import ActualPortEmuPhysicalWordCoeffMassBound432
import ActualPortEmuCanonicalWindOptional432
/-! Uniform finite FC operator norm bound from actual old source words
at R=1, using the literal CAR norm proof of Emu/Flare.Wits (snow and
cost_pe source bodies, only local names changed). The physical direct
PRE operator is independent of anchor dressing by exact algebra. This
is not a derivative or continuum bound. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
variable {n:Type*}[LinearOrder n][Fintype n]

theorem actualPortEmuCARCreationRemovalNorm432(u:Ket n)(x:Wave n):
    let P:=acts (create u) x; let W:=acts (remove u) x; ‖P‖^2+‖W‖^2=‖u‖^2*‖x‖^2:=by
  intro P W
  let U:=create u
  let V:=remove u
  have hP:inner ℂ P P=inner ℂ x (acts (V*U) x):=by
    change inner ℂ (acts U x) (acts U x)=_
    rw [act_mul,←act_inner V x (acts U x),show star V=U from star_star _]
  have hW:inner ℂ W W=inner ℂ x (acts (U*V) x):=by
    change inner ℂ (acts V x) (acts V x)=_
    rw [act_mul,←act_inner U x (acts V x)]
  have he:inner ℂ P P+inner ℂ W W=((‖u‖^2*‖x‖^2:ℝ):ℂ):=by
    rw [hP,hW,←inner_add_right,←act_add]
    change inner ℂ x (acts (remove u*create u+create u*remove u) x)=_
    rw [car,act_smul,act_one,inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  have hr := congrArg (RCLike.re (K:=ℂ)) he
  rw [map_add,RCLike.re_ofReal_pow,RCLike.re_ofReal_pow] at hr
  change ‖P‖^2+‖W‖^2=Complex.re ((‖u‖^2*‖x‖^2:ℝ):ℂ) at hr
  simpa only [Complex.ofReal_re] using hr

theorem actualPortEmuCARCreedNorm432(b:Bool)(u:Ket n):‖creed b u‖≤‖u‖:=by
  suffices p:‖create u‖≤‖u‖ by cases b; exact p; exact (norm_star _).trans_le p
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro i
  have hp:=actualPortEmuCARCreationRemovalNorm432 u i
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg i))).1
  rw [mul_pow]
  exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) hp

variable {N:Side}
theorem actualPortEmuOriginalNacNormOne432(o:Site N)(U:Bkg (More N))(t:E)(a:YM.CF.Emu.TagT):
    ‖(YM.CF.Emu.nac o U t 1 a).2‖=1:=by
  rw [actualPortEmuOriginalNacLight432]
  unfold actualPortEmuNac432
  dsimp only
  split_ifs <;> simp [norm_smul,actualPortEmuGain432,actualPortEmuHintNorm432]

theorem actualPortEmuOriginalZoneNormOne432(o:Site N)(U:Bkg (More N))(t:E)(l:List YM.CF.Emu.TagT):
    ‖YM.CF.Emu.zoneA o U t 1 id l‖≤1:=by
  induction l with
  | nil=>simp [YM.CF.Emu.zoneA,YM.CF.Emu.train,rollC]
  | cons a l ih=>
    change ‖creed (YM.CF.Emu.nac o U t 1 a).1 (YM.CF.Emu.nac o U t 1 a).2*YM.CF.Emu.zoneA o U t 1 id l‖≤1
    have h:=actualPortEmuCARCreedNorm432 (YM.CF.Emu.nac o U t 1 a).1 (YM.CF.Emu.nac o U t 1 a).2
    rw [actualPortEmuOriginalNacNormOne432] at h
    exact (norm_mul_le ..).trans ((mul_le_mul h ih (norm_nonneg _) zero_le_one).trans_eq (by ring))

theorem actualPortEmuDressedTestTermsNormOne432(o:Site N)(U:Bkg (More N))(t:E)(terms:List ActualPortEmuWordTerm432):
    ‖actualPortEmuDressedTestTerms432 o U t 1 terms‖≤actualPortEmuWordCoeffMass432 terms:=by
  induction terms with
  | nil=>simp [actualPortEmuDressedTestTerms432,actualPortEmuWordCoeffMass432]
  | cons a l ih=>
    change ‖star a.1 • YM.CF.Emu.zoneA o U t 1 id a.2+actualPortEmuDressedTestTerms432 o U t 1 l‖≤
      ‖a.1‖+actualPortEmuWordCoeffMass432 l
    refine (norm_add_le ..).trans (add_le_add ?_ ih)
    rw [norm_smul,norm_star]
    exact (mul_le_mul_of_nonneg_left (actualPortEmuOriginalZoneNormOne432 o U t a.2) (norm_nonneg _)).trans_eq (by ring)

theorem actualPortSeamFieldSignNorm432(d x:Site N)(f:ActualPortFieldLight432):‖actualPortSeamFieldSign432 d x f‖=1:=by
  unfold actualPortSeamFieldSign432
  split
  · have h:=congrArg norm (actualPortSeamSiteSignSquare432 d x)
    rw [norm_mul,norm_one] at h
    nlinarith [norm_nonneg (actualPortSeamSiteSign432 d x)]
  · simp

theorem actualPortWordSeamSignNorm432(d:Site N)(w:List (Site N×ActualPortFieldLight432)):
    ‖(w.map fun a=>actualPortSeamFieldSign432 d a.1 a.2).prod‖=1:=by
  induction w with
  | nil=>simp
  | cons a w ih=>simp [List.map_cons,List.prod_cons,norm_mul,actualPortSeamFieldSignNorm432,ih]

variable {m B:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortEmuReaderScaleOne432(o:Site (CSide m B))(w:List (Site (CSide m B)×ActualPortFieldLight432)):
    actualPortEmuReaderScale432 o 1 w=1:=by
  unfold actualPortEmuReaderScale432
  induction w with
  | nil=>rfl
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons,ih,mul_one,actualPortEmuPreFieldScale432,actualPortEmuCanonicalCover432,
      actualPortEmuCanonicalWind432,actualPortEmuGain432]
    split <;> norm_num

theorem actualPortPhysicalPreCARWordNormBound432(X:Sheen m B)(o:Site (CSide m B))(U:Skin m B)(t:E)
    (ord:Site (CSide m B)×ActualPortFieldLight432→Lattice.Order)(d:Site (CSide m B))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (w:List (Site (CSide m B)×ActualPortFieldLight432)):
    ‖actualPortPhysicalPreCARTest432 X U Z w‖≤(w.map fun a=>actualPortEmuMixedCoeffBudget432 Z a.2).prod:=by
  let N:=CSide m B
  let terms:=actualPortEmuReaderTerms432 X o U t 1 ord Z w
  have hm:=actualPortEmuWholeCoeffMassBound432 X o U t 1 (fun a=>actualPortEmuCanonicalCover432 o a.1) ord Prod.snd Z w
  change actualPortEmuWordCoeffMass432 terms≤_ at hm
  have htest:‖actualPortEmuDressedEvaluatedTest432 X o t 1 ord d Z w U‖≤actualPortEmuWordCoeffMass432 terms:=by
    unfold actualPortEmuDressedEvaluatedTest432
    rw [norm_smul,norm_star,actualPortWordSeamSignNorm432,one_mul]
    exact actualPortEmuDressedTestTermsNormOne432 o U t terms
  rw [actualPortEmuDressedActualLocalOperator432 X o U t 1 (by norm_num) ord d Z hZ w,
    norm_smul,norm_mul,norm_star,norm_star,actualPortWordSeamSignNorm432,actualPortEmuReaderScaleOne432,norm_one,one_mul,one_mul] at htest
  exact htest.trans hm
end
end Paper
#print axioms Paper.actualPortEmuCARCreationRemovalNorm432
#print axioms Paper.actualPortEmuCARCreedNorm432
#print axioms Paper.actualPortEmuOriginalNacNormOne432
#print axioms Paper.actualPortEmuOriginalZoneNormOne432
#print axioms Paper.actualPortEmuDressedTestTermsNormOne432
#print axioms Paper.actualPortSeamFieldSignNorm432
#print axioms Paper.actualPortWordSeamSignNorm432
#print axioms Paper.actualPortEmuReaderScaleOne432
#print axioms Paper.actualPortPhysicalPreCARWordNormBound432
