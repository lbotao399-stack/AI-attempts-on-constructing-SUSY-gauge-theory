import ActualOldNativeTFilterAliasBounds432
import ActualOldNativeTNextAliasPolePhysical432
import ActualHistoryAliasWeightMass432
import ActualOldUniformGhatBounds432
import ActualOrdinaryA0RegularFactorsAnalytic432
import ActualOldNativePrincipalF2InvBound432
import ActualOldBareRealHistoryCore432
import ActualOldNativeTUniformOldHistory432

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


/-! Exact original principal A0 coefficient pricing. The local R_step,
not cumulative remainder, and actual Sh/L² are the scalar sources.
No principal s inverse or new fit enters. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldNativeA0PrincipalPrice432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i j:Fin 4)
    (G F g R H V B Q D:ℝ)
    (hG:0≤G)(hF:0≤F)(hg:0<g)(hR:0≤R)(hH:0≤H)(hV:0<V)(hB:0<B)(hQ:0≤Q)(hD:0<D)
    (hGi:‖(actualOldDiagonalHistory432 steps).Ghat (histScale step.L p) i‖≤G)
    (hFi:‖histFilterStar step.L step.J (histScale step.L p) i‖≤F*(step.L:ℝ))
    (hgi:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p i‖)
    (hgj:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p j‖)
    (hRi:‖histOneStepRemainder (actualOldDiagonalHistory432 steps) step p i‖≤R)
    (hSh:‖histSh (actualOldDiagonalHistory432 steps) step p‖/(step.L:ℝ)^2≤H)
    (hv:V≤‖histVregular (actualOldDiagonalHistory432 steps) step p‖)
    (hb:B≤‖histLocalBoxPower step (histScale step.L p)‖)
    (hq:‖histQ (histScale step.L p) i‖≤Q/(step.L:ℝ))
    (hqs:‖histQstar p j‖≤Q)
    (hd:D≤‖actualRegularHscalar (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) p‖):
    ‖actualA0PrincipalSymbol (actualOldDiagonalHistory432 steps) step p i j‖≤
       (G*F/g+Q*((R/g+H/V)/B)*Q/(g*D))/(step.L:ℝ):=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let L:ℝ:=step.L
  let k:=histScale step.L p
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hFirst:‖if i=j then S.Ghat k i*histFilterStar step.L step.J k i/
      ((step.L:ℂ)^2*O.Ghat p i) else 0‖≤(G*F/g)/L:=by
    split
    · rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _≤ (G*(F*L))/(L^2*‖O.Ghat p i‖):=
          div_le_div_of_nonneg_right (mul_le_mul hGi hFi (norm_nonneg _) hG) (by positivity)
        _≤ (G*(F*L))/(L^2*g):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul_of_nonneg_left hgi (by positivity))
        _=_:=by field_simp [hL.ne',hg.ne'] <;> ring
    · rw [norm_zero];positivity
  have hrem:‖histOneStepRemainder S step p i/O.Ghat p i‖≤R/g:=by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hRi (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hR hg hgi)
  have hsh:‖histSh S step p/((step.L:ℂ)^2*histVregular S step p)‖≤H/V:=by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,←div_div]
    exact (div_le_div_of_nonneg_right hSh (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hH hV hv)
  have hbkt:‖(histOneStepRemainder S step p i/O.Ghat p i-
      histSh S step p/((step.L:ℂ)^2*histVregular S step p))/histLocalBoxPower step k‖≤(R/g+H/V)/B:=by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hrem hsh)) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hB hb)
  have hSecond:‖histQ k i*((histOneStepRemainder S step p i/O.Ghat p i-
      histSh S step p/((step.L:ℂ)^2*histVregular S step p))/histLocalBoxPower step k)*
      histQstar p j/(O.Ghat p j*actualRegularHscalar O p)‖≤
      Q*((R/g+H/V)/B)*Q/(g*D)/L:=by
    rw [norm_div,norm_mul,norm_mul,norm_mul]
    calc
      _≤ (Q/L)*((R/g+H/V)/B)*Q/(‖O.Ghat p j‖*‖actualRegularHscalar O p‖):=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hq hbkt (norm_nonneg _) (by positivity))
            hqs (norm_nonneg _) (by positivity)) (by positivity)
      _≤ (Q/L)*((R/g+H/V)/B)*Q/(g*D):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul hgj hd hD.le (norm_nonneg _))
      _=_:=by ring
  exact (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0PrincipalPrice432

/-! Exact original nonprincipal A0 scalar pricing, pays true alias
radius d via Gmer denominator d² and fine Q numerator d. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldNativeA0NonprincipalPrice432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(i j:Fin 4)
    (G F g Sp V B Q D E:ℝ)
    (hG:0≤G)(hF:0≤F)(hg:0<g)(hSp:0≤Sp)(hV:0<V)(hB:0≤B)(hQ:0≤Q)(hD:0<D)(hE:0≤E)
    (hGi:‖(actualOldDiagonalHistory432 steps).Gmer (histAliasMomentum step.L p l) i‖≤
      G*(step.L:ℝ)^2/(actualOldNativeAliasRadius432 step.L l)^2)
    (hGm:‖histMeanGmer (actualOldDiagonalHistory432 steps) (histAliasMomentum step.L p l)‖≤
      G*(step.L:ℝ)^2/(actualOldNativeAliasRadius432 step.L l)^2)
    (hFi:‖histFilterStar step.L step.J (histAliasMomentum step.L p l) i‖≤F*(step.L:ℝ)*actualHistAliasWeight432 step.L step.J l)
    (hgi:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p i‖)
    (hgj:g≤‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).Ghat p j‖)
    (hS:‖(actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step).s p‖≤Sp)
    (hv:V≤‖histVregular (actualOldDiagonalHistory432 steps) step p‖)
    (hb:‖histLocalBoxPower step (-(histAliasMomentum step.L p l))‖≤B*actualHistAliasWeight432 step.L step.J l)
    (hline:‖histLine step.L (histAliasMomentum step.L p l) i‖≤(step.L:ℝ)*E)
    (hline':‖histLine step.L (-(histAliasMomentum step.L p l)) i‖≤(step.L:ℝ)*E)
    (hq:‖histQ (histAliasMomentum step.L p l) i‖≤Q*actualOldNativeAliasRadius432 step.L l/(step.L:ℝ))
    (hqs:‖histQstar p j‖≤Q)
    (hd:D≤‖actualRegularHscalar (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step) p‖):
    ‖actualA0NonprincipalSymbol (actualOldDiagonalHistory432 steps) step p l i j‖≤
       (G*F*Sp/g+Q*B*(G/V+G*E^2/g)*Q/(g*D))/(step.L:ℝ)*
        actualHistAliasWeight432 step.L step.J l:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let L:ℝ:=step.L
  let k:=histAliasMomentum step.L p l
  let d:=actualOldNativeAliasRadius432 step.L l
  let W:=actualHistAliasWeight432 step.L step.J l
  have hL:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hd1:1≤d:=actualOldNativeAliasRadiusOne432 _ _
  have hd0:0<d:=by linarith
  have hW:0≤W:=actualHistAliasWeightNonnegative432 _ _ _
  have hFirst:‖if i=j then S.Gmer k i*histFilterStar step.L step.J k i*O.s p/
      ((step.L:ℂ)^4*O.Ghat p i) else 0‖≤(G*F*Sp/g)/L*W:=by
    split
    · rw [norm_div,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
      calc
        _≤ (G*L^2/d^2)*(F*L*W)*Sp/(L^4*‖O.Ghat p i‖):=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hGi hFi (norm_nonneg _) (by positivity))
            hS (norm_nonneg _) (by positivity)) (by positivity)
        _≤ (G*L^2/d^2)*(F*L*W)*Sp/(L^4*g):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul_of_nonneg_left hgi (by positivity))
        _=(G*F*Sp/g)/L*W/d^2:=by field_simp [hL.ne',hg.ne',hd0.ne'] <;> ring
        _≤_:=div_le_self (by positivity) (by nlinarith)
    · rw [norm_zero];positivity
  have hMean:‖histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)‖≤(G/V)/d^2:=by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _≤ (G*L^2/d^2)/(L^2*‖histVregular S step p‖):=div_le_div_of_nonneg_right hGm (by positivity)
      _≤ (G*L^2/d^2)/(L^2*V):=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hv (by positivity))
      _=_:=by field_simp [hL.ne',hV.ne',hd0.ne'] <;> ring
  have hLine:‖S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/
          ((step.L:ℂ)^4*O.Ghat p i)‖≤(G*E^2/g)/d^2:=by
    rw [norm_div,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _≤ (G*L^2/d^2)*(L*E)*(L*E)/(L^4*‖O.Ghat p i‖):=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hGi hline (norm_nonneg _) (by positivity)) hline'
          (norm_nonneg _) (by positivity)) (by positivity)
      _≤ (G*L^2/d^2)*(L*E)*(L*E)/(L^4*g):=div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hgi (by positivity))
      _=_:=by field_simp [hL.ne',hg.ne',hd0.ne'] <;> ring
  have hBracket:‖histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/((step.L:ℂ)^4*O.Ghat p i)‖≤
      (G/V+G*E^2/g)/d^2:=(norm_sub_le _ _).trans ((add_le_add hMean hLine).trans_eq (by ring))
  have hSecond:‖histQ k i*histLocalBoxPower step (-k)*
      (histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/((step.L:ℂ)^4*O.Ghat p i))*
      histQstar p j/(O.Ghat p j*actualRegularHscalar O p)‖≤
      Q*B*(G/V+G*E^2/g)*Q/(g*D)/L*W:=by
    rw [norm_div,norm_mul,norm_mul,norm_mul,norm_mul]
    calc
      _≤ (Q*d/L)*(B*W)*((G/V+G*E^2/g)/d^2)*Q/(‖O.Ghat p j‖*‖actualRegularHscalar O p‖):=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul hq hb (norm_nonneg _) (by positivity))
          hBracket (norm_nonneg _) (by positivity)) hqs (norm_nonneg _) (by positivity)) (by positivity)
      _≤ (Q*d/L)*(B*W)*((G/V+G*E^2/g)/d^2)*Q/(g*D):=div_le_div_of_nonneg_left (by positivity)
          (by positivity) (mul_le_mul hgj hd hD.le (norm_nonneg _))
      _=Q*B*(G/V+G*E^2/g)*Q/(g*D)/L*W/d:=by field_simp [hL.ne',hg.ne',hD.ne',hV.ne',hd0.ne'] <;> ring
      _≤_:=div_le_self (by positivity) hd1
  exact (norm_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq (by ring))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0NonprincipalPrice432
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
def actualOldNativeA0UniformWidth432(J K:ℕ)(κmin:ℝ):ℝ:=
  min (actualOldNativeTUniformWidth432 J K κmin) (actualOldNativeA0VWidth432 J K κmin)

def actualOldNativeA0UniformConstant432(J K:ℕ)(κmin w:ℝ):ℝ:=
  let G:=actualOldHistUniformGhatUpper432 J κmin
  let F:=actualOldNativeOneStepFilterConstant432 K w
  let g:=actualHistUniformPrincipalm432 K/2
  let M:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  let R:=288*F^2*G*M+κmin⁻¹
  let H:=(actualOldNativeBoxAliasConstant432 K (1/100))^2*(288*G)*M
  let V:=actualOldNativeA0VLower432 J K/2
  let B:=actualOldNativePrincipalBoxLower432 w^K
  let Q:=(2+Real.exp 1)*(6+2*Real.pi)
  let D:=actualOldHistUniformHRealLower432 K κmin/2
  let Sp:=100*Real.exp 10
  let E:=Real.exp w
  let Bn:=actualOldNativeBoxAliasConstant432 K w
  max (G*F/g+Q*((R/g+H/V)/B)*Q/(g*D))
    ((288*G)*F*Sp/g+Q*Bn*((288*G)/V+(288*G)*E^2/g)*Q/(g*D))

set_option maxHeartbeats 2500000 in
theorem actualOldNativeA0UniformOldHistory432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeA0UniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(l:HistAlias step.L)(i j:Fin 4):
    ‖actualRegularA0Alias (actualOldDiagonalHistory432 steps) step p l i j‖≤
      actualOldNativeA0UniformConstant432 J step.J κmin w/(step.L:ℝ)*
        actualHistAliasWeight432 step.L step.J l:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let G:=actualOldHistUniformGhatUpper432 J κmin
  let F:=actualOldNativeOneStepFilterConstant432 K w
  let g:=actualHistUniformPrincipalm432 K/2
  let M:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  let R:=288*F^2*G*M+κmin⁻¹
  let H:=(actualOldNativeBoxAliasConstant432 K (1/100))^2*(288*G)*M
  let V:=actualOldNativeA0VLower432 J K/2
  let B:=actualOldNativePrincipalBoxLower432 w^K
  let Q:=(2+Real.exp 1)*(6+2*Real.pi)
  let D:=actualOldHistUniformHRealLower432 K κmin/2
  let Sp:=100*Real.exp 10
  let E:=Real.exp w
  let Bn:=actualOldNativeBoxAliasConstant432 K w
  let L:ℝ:=step.L
  have hLp:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  obtain ⟨hoW,hoWP,hoS⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  obtain ⟨hoP,hoPsmall,hoGlo⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 K (steps++[step]) hAO hK1 κmin hmin hκO
  obtain ⟨hvW,hvsmall,hVlo⟩:=actualOldNativeA0VPhysicalNonzero432 J steps hA hJ κmin hmin hκ step hOdd hK1 hκs
  have hwT:w≤actualOldNativeTUniformWidth432 J K κmin:=hwU.trans (min_le_left _ _)
  have hwV:w≤actualOldNativeA0VWidth432 J K κmin:=hwU.trans (min_le_right _ _)
  have hw0:w≤1/100:=hwT.trans (min_le_left _ _)
  have hwo:w≤actualOldHistUniformHWidth432 K κmin:=(hwT.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hwp:w≤actualOldHistUniformPrincipalWidth432 K κmin:=by linarith
  have hG:0≤G:=(actualOldHistUniformGhatUpperPositive432 J κmin hmin).le
  have hg:0<g:=div_pos (actualHistUniformPrincipalmPositive432 K) (by norm_num)
  have hD:0<D:=div_pos (actualOldHistUniformHRealLowerPositive432 K κmin hmin) (by norm_num)
  have hV:0<V:=div_pos (mul_pos (pow_pos (actualOldNativePrincipalBoxLowerPositive432 0) _)
    (actualHistUniformALowerPositive432 J)) (by norm_num)
  have hB:0<B:=pow_pos (actualOldNativePrincipalBoxLowerPositive432 w) _
  have hBn:0≤Bn:=by unfold Bn actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hF:0≤F:=by unfold F actualOldNativeOneStepFilterConstant432 actualOldNativeBoxAliasConstant432 actualHistAliasLineConstant432;positivity
  have hR:0≤R:=by unfold R;positivity
  have hH:0≤H:=by unfold H;positivity
  have hQ:0≤Q:=by unfold Q;positivity
  have hSp:0≤Sp:=by unfold Sp;positivity
  have hE:0≤E:=by unfold E;positivity
  have hLine:4*w≤actualHistPrincipalLineLowerConst432:=by
    unfold actualHistPrincipalLineLowerConst432
    apply (le_div_iff₀ (by positivity:0<3*Real.pi)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show Real.pi≤4 from Real.pi_lt_four.le) hw.le]
  have hxp:∀i,|(p i).re|≤3*Real.pi/2:=by intro i; linarith [(hp i).1,Real.pi_gt_three]
  have hyp:∀i,|(p i).im|≤w:=fun i=>(hp i).2.le
  have hnp:∀i,‖p i‖≤6:=actualOldNativeThinBoxNorm432 w hw0 p hp
  have hak:∀l:HistAlias step.L,histAliasMomentum step.L p l∈actualHistoryComplexBox432 w:=
    fun l=>actualOldNativeAliasThinBox432 step.L hOdd w hw p hp l
  have hOpen:∀q∈actualHistoryComplexBox432 w,q∈actualHistoryUniformOpenBox432:=by
    intro q hq
    rw [←actualHistoryUniformBoxEq432]
    exact actualOldNativeThinBoxMono432 w (1/100) hw0 q hq
  have hGhat:∀l:HistAlias step.L,∀i,‖S.Ghat (histAliasMomentum step.L p l) i‖≤G:=fun l i=>
     actualOldDiagonalHistoryUniformGhatUpper432 J steps hA hJ κmin hmin hκ _ (hOpen _ (hak l)) i
  have hGlo:∀i,g≤‖O.Ghat p i‖:=by
    intro i
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact (hoGlo p (actualOldNativeThinBoxMono432 w _ hwp p hp)).2.2 i
  have hDlo:D≤‖actualRegularHscalar O p‖:=by
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact hoS p (actualOldNativeThinBoxMono432 w _ hwo p hp)
  have hVlo':V≤‖histVregular S step p‖:=hVlo p (actualOldNativeThinBoxMono432 w _ hwV p hp)
  have hS:‖O.s p‖≤Sp:=by
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryUniformSUpper432 (steps++[step]) p (actualHistoryUniformOpenInside432 p (hOpen p hp))
  have hQstar:‖histQstar p j‖≤Q:=by
    unfold histQstar
    apply (actualHistQUpper432 (-p) j w (by simpa using hyp j)).trans
    have h1:Real.exp w≤Real.exp 1:=Real.exp_le_exp.mpr (by linarith)
    unfold Q
    nlinarith [Real.pi_pos,Real.exp_pos 1]
  have hq:∀l:HistAlias step.L,‖histQ (histAliasMomentum step.L p l) i‖≤Q*actualOldNativeAliasRadius432 step.L l/L:=
    fun l=>actualOldNativeAliasQLinear432 step p l i (hnp i) ((hyp i).trans hw0)
  have hFilter:∀l:HistAlias step.L,‖histFilterStar step.L step.J (histAliasMomentum step.L p l) i‖≤F*L*actualHistAliasWeight432 step.L step.J l:=
    fun l=>(actualOldNativeOneStepFilterBoth432 step hOdd p l w hw.le hxp hyp i).2
  unfold actualRegularA0Alias
  split
  · rename_i hl
    subst l
    have hGP:=hGhat (histPrincipalAlias step.L step.hL) i
    have hFP:=hFilter (histPrincipalAlias step.L step.hL)
    have hQP:=hq (histPrincipalAlias step.L step.hL)
    rw [histAliasPrincipalMomentum] at hGP hFP hQP
    rw [actualHistAliasWeightPrincipal432,mul_one] at hFP
    have hRad:actualOldNativeAliasRadius432 step.L (histPrincipalAlias step.L step.hL)=1:=by
      simp [actualOldNativeAliasRadius432,actualHistAliasSquare432,actualHistAliasRealOffset432,
        actualHistAliasOffset432,histPrincipalAlias]
    rw [hRad,mul_one] at hQP
    have hBp:B≤‖histLocalBoxPower step (histScale step.L p)‖:=by
      unfold histLocalBoxPower
      rw [norm_pow]
      exact pow_le_pow_left₀ (actualOldNativePrincipalBoxLowerPositive432 w).le
        (actualOldNativePrincipalBoxComplexLower432 step.L step.hL p w hw.le (by linarith) hLine hxp hyp) _
    have hRem:‖histOneStepRemainder S step p i‖≤R:=
      actualOldNativeOneStepRemainderBound432 steps step hOdd hK1 p w G κmin hw.le hw0 hG hmin hκs hxp hyp hGhat i
    have hSh:‖histSh S step p‖/L^2≤H:=
      actualOldNativeA0ShPhysicalBeforeL432 J steps hA hJ κmin hmin hκ step hOdd hK1 p (hOpen p hp)
    have hh:=actualOldNativeA0PrincipalPrice432 steps step p i j G F g R H V B Q D
      hG hF hg hR hH hV hB hQ hD hGP hFP (hGlo i) (hGlo j) hRem hSh hVlo' hBp hQP hQstar hDlo
    rw [actualHistAliasWeightPrincipal432,mul_one]
    exact hh.trans (div_le_div_of_nonneg_right (le_max_left _ _) hLp.le)
  · rename_i hl
    let k:=histAliasMomentum step.L p l
    let d:=actualOldNativeAliasRadius432 step.L l
    let W:=actualHistAliasWeight432 step.L step.J l
    have hd:0<d:=lt_of_lt_of_le (by norm_num) (actualOldNativeAliasRadiusOne432 _ _)
    have hW:=actualHistAliasWeightNonnegative432 step.L step.J l
    have hden:=actualOldNativeNextAliasPoleLower432 steps step hOdd p l hl hxp (fun i=>(hyp i).trans hw0)
    have hGm:∀a,‖S.Gmer k a‖≤(288*G)*L^2/d^2:=by
      intro a
      unfold ActualDiagonalPoleSplit.Gmer
      rw [norm_div]
      calc
        _≤G/‖S.s k‖:=div_le_div_of_nonneg_right (hGhat l a) (norm_nonneg _)
        _≤G/((1/288:ℝ)*d^2/L^2):=div_le_div_of_nonneg_left hG (by positivity) hden
        _=_:=by field_simp [hLp.ne',hd.ne'] <;> ring
    have hMean:‖histMeanGmer S k‖≤(288*G)*L^2/d^2:=by
      unfold histMeanGmer
      rw [norm_div,show ‖(4:ℂ)‖=4 by norm_num]
      apply (div_le_iff₀ (by norm_num:0<(4:ℝ))).mpr
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _=>hGm a)).trans_eq (by simp;ring))
    have hBox:‖histLocalBoxPower step (-k)‖≤Bn*W:=
      (actualOldNativeTBoxAliasBounds432 step hOdd p l w hw.le hxp hyp).2
    have hNegLine:‖histLine step.L (-k) i‖≤L*E:=
      actualOldNativeTLineAliasBound432 step p l w hw.le hyp i
    have hPosLine:‖histLine step.L k i‖≤L*E:=by
      have h:=actualOldNativeTLineAliasBound432 step (-p) (actualHistAliasFlip432 step.L l) w hw.le (by simpa using hyp) i
      rw [actualHistAliasFlipMomentum432 step.L hOdd,neg_neg] at h
      exact h
    have hh:=actualOldNativeA0NonprincipalPrice432 steps step p l i j (288*G) F g Sp V Bn Q D E
      (by positivity) hF hg hSp hV hBn hQ hD hE (hGm i) hMean (hFilter l) (hGlo i) (hGlo j)
      hS hVlo' hBox hPosLine hNegLine (hq l) hQstar hDlo
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hLp.le) hW)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0UniformOldHistory432
