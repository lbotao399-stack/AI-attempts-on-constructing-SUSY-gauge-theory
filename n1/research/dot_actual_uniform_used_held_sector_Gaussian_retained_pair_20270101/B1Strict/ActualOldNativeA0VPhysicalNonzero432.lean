import ActualOldNativeTFilterAliasBounds432
import ActualOldNativeTNextAliasPolePhysical432
import ActualHistoryAliasWeightMass432
import ActualOldUniformGhatBounds432
import ActualOrdinaryA0RegularFactorsAnalytic432
import ActualOldNativePrincipalF2InvBound432
import ActualOldBareRealHistoryCore432

/-! Actual original Sh = finite nonprincipal scalar sum in A0 Vregular.
True old same normalized alias pole and literal both boxes pay a
uniform before-L bound for Sh/L². No arbitrary first-inverse fit. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.HardTwo

theorem actualOldNativeA0ShBeforeL432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJ:1≤step.J)
    (p:HistMomentum)(w G:ℝ)(hw:0≤w)(hw1:w≤1/100)(hG:0≤G)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hGhat:∀l:HistAlias step.L,∀i,‖(actualOldDiagonalHistory432 steps).Ghat (histAliasMomentum step.L p l) i‖≤G):
    ‖histSh (actualOldDiagonalHistory432 steps) step p‖/(step.L:ℝ)^2≤
      (actualOldNativeBoxAliasConstant432 step.J w)^2*(288*G)*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4:=by
  let L:ℝ:=step.L
  let B:=actualOldNativeBoxAliasConstant432 step.J w
  let S:=actualOldDiagonalHistory432 steps
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hB:0≤B:=by unfold B actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hmean(l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
      ‖histMeanGmer S (histAliasMomentum step.L p l)‖≤288*G*L^2:=by
    let k:=histAliasMomentum step.L p l
    let d:=actualOldNativeAliasRadius432 step.L l
    have hd:1≤d:=actualOldNativeAliasRadiusOne432 _ _
    have h1:(1/288:ℝ)*d^2/L^2≤‖S.s k‖:=actualOldNativeNextAliasPoleLower432 steps step hOdd p l hl hx (fun i=>(hy i).trans hw1)
    have hfloor:0<(1/288:ℝ)/L^2:=by positivity
    have hden:(1/288:ℝ)/L^2≤‖S.s k‖:=by
      refine le_trans ?_ h1
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hentry(i:Fin 4):‖S.Gmer k i‖≤288*G*L^2:=by
      unfold ActualDiagonalPoleSplit.Gmer
      rw [norm_div]
      calc
        _≤G/((1/288:ℝ)/L^2):=div_le_div_of_nonneg_left hG hfloor hden |>.trans' (div_le_div_of_nonneg_right (hGhat l i) (norm_nonneg _))
        _=_:=by field_simp [hL.ne'] <;> ring
    unfold histMeanGmer
    rw [norm_div,show ‖(4:ℂ)‖=4 by norm_num]
    apply div_le_iff₀ (by norm_num : (0:ℝ)<4) |>.mpr
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>hentry i)).trans_eq (by simp;ring))
  unfold histSh
  apply (div_le_iff₀ (by positivity : 0<(step.L:ℝ)^2)).mpr
  calc
    _≤∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
        B^2*(288*G*L^2)*(actualHistAliasWeight432 step.L step.J l)^2:=by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl=>?_))
      have hW:=actualHistAliasWeightNonnegative432 step.L step.J l
      have hb:=actualOldNativeTBoxAliasBounds432 step hOdd p l w hw hx hy
      rw [norm_mul,norm_mul]
      exact (mul_le_mul (mul_le_mul hb.1 hb.2 (norm_nonneg _) (by positivity))
        (hmean l (Finset.mem_erase.mp hl).1) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _≤∑l:HistAlias step.L,B^2*(288*G*L^2)*(actualHistAliasWeight432 step.L step.J l)^2:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro l _ _
      positivity
    _=B^2*(288*G*L^2)*∑l:HistAlias step.L,(actualHistAliasWeight432 step.L step.J l)^2:=by rw [Finset.mul_sum]
    _≤_:= (mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 step.L step.J hJ)
      (show 0≤B^2*(288*G*L^2) by positivity)).trans_eq (by dsimp [B,L];ring)

theorem actualOldNativeAliasStrictBox432(P:ℕ)(hP:P%2=1)(p:HistMomentum)
    (hp:p∈actualHistoryUniformOpenBox432)(l:HistAlias P):
    histAliasMomentum P p l∈actualHistoryUniformOpenBox432:=by
  have hPn:0<P:=by omega
  have hPr:0<(P:ℝ):=by exact_mod_cast hPn
  have hP1:(1:ℝ)≤P:=by exact_mod_cast (show 1≤P by omega)
  rw [←actualHistoryUniformBoxEq432] at hp ⊢
  intro i
  have hi:=hp i
  change |(histAliasMomentum P p l i).re|<Real.pi+1/100 ∧
    |(histAliasMomentum P p l i).im|<1/100
  constructor
  · rw [actualHistAliasRe432,abs_div,abs_of_pos hPr]
    apply (div_lt_iff₀ hPr).mpr
    calc
      _≤|(p i).re|+|2*Real.pi*actualHistAliasRealOffset432 P l i|:=abs_add_le _ _
      _<Real.pi+1/100+2*Real.pi*((P-1:ℝ)/2):=by
        rw [abs_mul,abs_of_pos (by positivity:0<2*Real.pi)]
        exact add_lt_add_of_lt_of_le hi.1 (mul_le_mul_of_nonneg_left
          (actualHistAliasOffsetBound432 P hP l i) (by positivity))
      _≤_:=by nlinarith
  · rw [actualHistAliasImag432 P hPn p l i,abs_div,abs_of_pos hPr]
    apply (div_lt_iff₀ hPr).mpr
    exact hi.2.trans_le (by nlinarith)

theorem actualOldNativeA0ShPhysicalBeforeL432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hStepJ:1≤step.J)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432):
    ‖histSh (actualOldDiagonalHistory432 steps) step p‖/(step.L:ℝ)^2≤
      (actualOldNativeBoxAliasConstant432 step.J (1/100))^2*
      (288*actualOldHistUniformGhatUpper432 J κmin)*
      (∑'z:ℤ,actualHistIntegerWeight432 z)^4:=by
  have hp':=actualHistoryUniformOpenInside432 p hp
  exact actualOldNativeA0ShBeforeL432 steps step hOdd hStepJ p (1/100)
    (actualOldHistUniformGhatUpper432 J κmin) (by norm_num) le_rfl
    (actualOldHistUniformGhatUpperPositive432 J κmin hmin).le
    (actualHistoryNumericalCubeWide432 p hp') (fun i=>(hp' i).2)
    (fun l i=>actualOldDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ
      _ (actualOldNativeAliasStrictBox432 step.L hOdd p hp l) i)

def actualOldNativeA0VUpper432(J K:ℕ)(κmin:ℝ):ℝ:=
  let B:=actualOldNativeBoxAliasConstant432 K (1/100)
  let G:=actualOldHistUniformGhatUpper432 J κmin
  B^2*G+100*Real.exp 10*(B^2*(288*G)*(∑'z:ℤ,actualHistIntegerWeight432 z)^4)

theorem actualOldNativeA0VPhysicalUpper432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hStepJ:1≤step.J)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432):
    ‖histVregular (actualOldDiagonalHistory432 steps) step p‖≤
      actualOldNativeA0VUpper432 J step.J κmin:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let B:=actualOldNativeBoxAliasConstant432 step.J (1/100)
  let G:=actualOldHistUniformGhatUpper432 J κmin
  let k:=histScale step.L p
  let M:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  have hB:0≤B:=by unfold B actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hG:0≤G:=(actualOldHistUniformGhatUpperPositive432 J κmin hmin).le
  have hp':=actualHistoryUniformOpenInside432 p hp
  have hk:k∈actualHistoryUniformOpenBox432:=by
    change histScale step.L p∈actualHistoryUniformOpenBox432
    rw [←histAliasPrincipalMomentum step.L step.hL]
    exact actualOldNativeAliasStrictBox432 step.L hOdd p hp _
  have hmean:‖histMeanGhat S k‖≤G:=by
    unfold histMeanGhat
    rw [norm_div,show ‖(4:ℂ)‖=4 by norm_num]
    apply (div_le_iff₀ (by norm_num:0<(4:ℝ))).mpr
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>
      actualOldDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ k hk i)).trans_eq (by simp;ring))
  have hb:=actualOldNativeTBoxAliasBounds432 step hOdd p (histPrincipalAlias step.L step.hL) (1/100)
    (by norm_num) (actualHistoryNumericalCubeWide432 p hp') (fun i=>(hp' i).2)
  rw [histAliasPrincipalMomentum,actualHistAliasWeightPrincipal432,mul_one] at hb
  have hs:‖O.s p‖≤100*Real.exp 10:=by
    have he:actualOldDiagonalHistory432 (steps++[step])=O:=by
      simp [O,S,actualOldDiagonalHistory432,List.foldl_append]
    rw [←he]
    exact actualOldDiagonalHistoryUniformSUpper432 _ p hp'
  have hSh:=actualOldNativeA0ShPhysicalBeforeL432 J steps hA hJ κmin hmin hκ step hOdd hStepJ p hp
  change ‖histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGhat S k+
    O.s p*histSh S step p/(step.L:ℂ)^2‖≤_
  calc
    _≤‖histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGhat S k‖+
      ‖O.s p*histSh S step p/(step.L:ℂ)^2‖:=norm_add_le _ _
    _≤B^2*G+100*Real.exp 10*(B^2*(288*G)*M):=by
      rw [norm_mul,norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_natCast,pow_two B,mul_div_assoc]
      exact add_le_add (mul_le_mul (mul_le_mul hb.1 hb.2 (norm_nonneg _) hB) hmean
        (norm_nonneg _) (by positivity)) (mul_le_mul hs (by simpa [pow_two,B,G,M,S] using hSh) (by positivity) (by positivity))
    _=_:=rfl

theorem actualOldNativeA0VPhysicalAnalytic432(steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,s.L%2=1)(step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432):
    AnalyticAt ℂ (histVregular (actualOldDiagonalHistory432 steps) step) p:=by
  have hp':=actualHistoryUniformOpenInside432 p hp
  apply actualA0VregularAnalyticAt432
  · exact actualOldHistoryUniformPoleAnalytic432 steps hL _ (actualHistScaleNumericalCube432 step.L hOdd p hp')
  · intro l _
    exact actualOldHistoryUniformPoleAnalytic432 steps hL _ (actualHistAliasNumericalCube432 step.L hOdd p hp' l)
  · intro l hl
    exact actualOldCumulativeNextNonprincipalSafe432 steps hL step hOdd p hp' l (Finset.mem_erase.mp hl).1

theorem actualOldNativeA0VPositiveNormAdd432(a b:ℂ)
    (ha:ActualHistNonnegative432 a)(hb:ActualHistNonnegative432 b):
    ‖a‖≤‖a+b‖:=by
  obtain ⟨u,hu,rfl⟩:=ha
  obtain ⟨v,hv,rfl⟩:=hb
  rw [←Complex.ofReal_add,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg (add_nonneg hu hv)]
  linarith

def actualOldNativeA0VLower432(J K:ℕ):ℝ:=
  (actualOldNativePrincipalBoxLower432 0)^(2*K)*actualHistUniformALower432 J

theorem actualOldNativeA0VPhysicalRealLower432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hκs:κmin≤step.κ)
    (p:HistMomentum)(hp:p∈actualHistoryUniformOpenBox432)(hr:∀i,(p i).im=0):
    actualOldNativeA0VLower432 J step.J≤
       ‖histVregular (actualOldDiagonalHistory432 steps) step p‖:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let k:=histScale step.L p
  let A:=actualHistUniformALower432 J
  let B:=actualOldNativePrincipalBoxLower432 0
  have ha:0<A:=actualHistUniformALowerPositive432 J
  have hb:0<B:=actualOldNativePrincipalBoxLowerPositive432 0
  have hp':=actualHistoryUniformOpenInside432 p hp
  have hpr:=actualHistoryUniformRealInside432 p hp hr
  have hκold:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hk:k∈actualHistoryUniformOpenBox432:=by
    change histScale step.L p∈actualHistoryUniformOpenBox432
    rw [←histAliasPrincipalMomentum step.L step.hL]
    exact actualOldNativeAliasStrictBox432 step.L hOdd p hp _
  have hkr:∀i,(k i).im=0:=by
    intro i
    simp [k,histScale,Complex.div_natCast_im,hr]
  have hK:=actualOldHistoryPositiveSplit432 steps hκold k (actualHistoryUniformRealInside432 k hk hkr)
  have hg:∀i,ActualHistPositive432 (S.Ghat k i):=fun i=>actualHistoryGhatPositive432 S k hK i
  choose f hf hfe using hg
  have hmean:histMeanGhat S k=(((∑i:Fin 4,f i)/4:ℝ):ℂ):=by
    unfold histMeanGhat
    simp_rw [hfe]
    push_cast
    rfl
  have hflo:∀i,A≤f i:=by
    intro i
    have h:=actualOldDiagonalHistoryUniformGhatRealLower432 J steps hA κmin hmin hκ k hk hkr i
    change A≤‖S.Ghat k i‖ at h
    rwa [hfe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hf i)] at h
  have hsum:4*A≤∑i:Fin 4,f i:=by
    exact (Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>hflo i)).trans' (by simp)
  have hfm:0≤(∑i:Fin 4,f i)/4:=by linarith
  have hm: A≤‖histMeanGhat S k‖:=by
    rw [hmean,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hfm]
    linarith
  have hmn:ActualHistNonnegative432 (histMeanGhat S k):=⟨_,hfm,hmean⟩
  have hboxNeg:histLocalBoxPower step (-k)=star (histLocalBoxPower step k):=by
    unfold histLocalBoxPower
    rw [actualHistBoxConj432 step.L k hkr]
    simp
  have hbox: B^step.J≤‖histLocalBoxPower step k‖:=by
    unfold histLocalBoxPower
    rw [norm_pow]
    exact pow_le_pow_left₀ hb.le (actualOldNativePrincipalBoxComplexLower432 step.L step.hL p 0
      (by norm_num) (by norm_num) (by have hh:=actualOldNativePrincipalLineHalfPositive432; unfold actualOldNativePrincipalLineHalf432 at hh; linarith)
      (actualHistoryNumericalCubeWide432 p hp') (by simp [hr])) _
  have hSh:ActualHistNonnegative432 (histSh S step p):=by
    unfold histSh
    apply actualHistNNSum432
    intro l hl
    let q:=histAliasMomentum step.L p l
    have hq:=actualHistoryNonprincipalRealPuncture432 step.L step.hL p hpr l (Finset.mem_erase.mp hl).1
    have hP:=actualOldHistoryPositiveSplit432 steps hκold q (actualHistoryAliasRealCube432 step.L step.hL p hpr l)
    have hD: S.s q≠0:=actualOldCumulativeNextNonprincipalSafe432 steps
      (fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1) step hOdd p hp' l (Finset.mem_erase.mp hl).1
    have hconj:histLocalBoxPower step (-q)=star (histLocalBoxPower step q):=by
      unfold histLocalBoxPower
      rw [actualHistBoxConj432 step.L q hq.1]
      simp
    change ActualHistNonnegative432 (histLocalBoxPower step q*histLocalBoxPower step (-q)*histMeanGmer S q)
    rw [hconj]
    exact actualHistNNmul432 (actualHistNormSqNN432 _) (actualHistPosToNonneg432 (actualA0MeanGmerPositive432 S q hP hD))
  have hs:ActualHistNonnegative432 (O.s p):=by
    have he:actualOldDiagonalHistory432 (steps++[step])=O:=by simp [O,S,actualOldDiagonalHistory432,List.foldl_append]
    rw [←he]
    exact (actualOldHistoryPositiveSplit432 (steps++[step]) (fun t ht=>by
      simp only [List.mem_append,List.mem_singleton] at ht
      rcases ht with ht|rfl
      · exact hκold t ht
      · exact hmin.trans_le hκs) p hpr).s
  have hL:ActualHistPositive432 ((step.L:ℂ)^2):=by
    refine ⟨(step.L:ℝ)^2,by exact pow_pos (by exact_mod_cast step.hL : (0:ℝ)<step.L) _,by push_cast;rfl⟩
  let term:=histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGhat S k
  have ht:ActualHistNonnegative432 term:=by
    unfold term
    rw [hboxNeg]
    exact actualHistNNmul432 (actualHistNormSqNN432 _) hmn
  have hterm:B^(2*step.J)*A≤‖term‖:=by
    unfold term
    rw [norm_mul,norm_mul,hboxNeg,norm_star]
    rw [Nat.mul_comm,pow_mul,pow_two]
    exact mul_le_mul (mul_le_mul hbox hbox (by positivity) (norm_nonneg _)) hm ha.le (by positivity)
  exact hterm.trans (actualOldNativeA0VPositiveNormAdd432 _ _ ht (actualHistNNdiv432 (actualHistNNmul432 hs hSh) hL))

def actualOldNativeA0VWidth432(J K:ℕ)(κmin:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (1/100) (actualOldNativeA0VUpper432 J K κmin)
    (actualOldNativeA0VLower432 J K)

theorem actualOldNativeA0VPhysicalNonzero432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hStepJ:1≤step.J)(hκs:κmin≤step.κ):
    0<actualOldNativeA0VWidth432 J step.J κmin ∧
    actualOldNativeA0VWidth432 J step.J κmin≤1/200 ∧
    ∀p∈actualHistoryComplexBox432 (actualOldNativeA0VWidth432 J step.J κmin),
      actualOldNativeA0VLower432 J step.J/2≤‖histVregular (actualOldDiagonalHistory432 steps) step p‖:=by
  let F:=histVregular (actualOldDiagonalHistory432 steps) step
  let C:=actualOldNativeA0VUpper432 J step.J κmin
  let m:=actualOldNativeA0VLower432 J step.J
  have hG:0≤actualOldHistUniformGhatUpper432 J κmin:=(actualOldHistUniformGhatUpperPositive432 J κmin hmin).le
  have hC:0≤C:=by unfold C actualOldNativeA0VUpper432;positivity
  have hm:0<m:=by
    unfold m actualOldNativeA0VLower432
    exact mul_pos (pow_pos (actualOldNativePrincipalBoxLowerPositive432 0) _) (actualHistUniformALowerPositive432 J)
  have hL:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have h:=actualHistoryUniformRealLowerAtWidth432 F (1/100) C m (by norm_num) hC hm
    (fun p hp=>actualOldNativeA0VPhysicalAnalytic432 steps hL step hOdd p (actualHistoryUniformBoxEq432 ▸ hp))
    (fun p hp=>actualOldNativeA0VPhysicalUpper432 J steps hA hJ κmin hmin hκ step hOdd hStepJ p (actualHistoryUniformBoxEq432 ▸ hp))
    (fun p hp hr=>actualOldNativeA0VPhysicalRealLower432 J steps hA κmin hmin hκ step hOdd hκs p (actualHistoryUniformBoxEq432 ▸ hp) hr)
  convert h using 1 <;> norm_num [F,C,m,actualOldNativeA0VWidth432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0VPhysicalNonzero432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0VPhysicalRealLower432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0VPhysicalUpper432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0VPhysicalAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAliasStrictBox432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0ShPhysicalBeforeL432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0ShBeforeL432
