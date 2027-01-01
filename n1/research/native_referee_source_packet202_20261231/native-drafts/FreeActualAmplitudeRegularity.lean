import FreePointGramFromSmear

/-! Actual finite-word amplitude Borel measurability and permutation
law. Work with the literal open-term recursion, not an arbitrary
Fock-state representative. This is the remaining direct-integral
source of the annihilation estimate. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open LatticeGap
namespace LinearJets.RadialGaussian
open FreePermutationGramLite

theorem pairKernel_meas (a b:Factor):Measurable(pairKernel a b):=by
  have hc:ContinuousOn(pairKernel a b)nz:=(pair_smooth a b).continuousOn
  have hn:nz.MeasurableSet:=nz_open.measurableSet
  have eq:pairKernel a b=nz.indicator(pairKernel a b)+({0}:Set R4).indicator
      (fun _=>pairKernel a b 0):=by
    funext x
    by_cases h:x=0
    · subst x;simp[nz]
    · simp[nz,h]
  rw[eq]
  exact (hc.measurableOn hn).indicator.add (measurable_const.indicator measurableSet_singleton)

theorem evenWave_meas(a:Factor):Measurable(fun p:EvenMode=>evenWave p.1 a p.2):=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · unfold evenWave curvatureWave derivativeWave transverseColumn k spatialEmbed energy
    fun_prop
  · exact measurable_const

theorem oddWave_meas(a:Factor):Measurable(fun p:OddMode=>oddWave p.1 a p.2):=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · exact measurable_const
  · unfold oddWave spinorWave spinProjector derivativeWave spatialSlash spatialEmbed k energy
    fun_prop

theorem atEven_meas{k:ℕ}(a:Tagged k):
    Measurable(fun z:(Fin k→R4)×EvenMode=>atEven z.1 a z.2):=by
  unfold atEven positivePhase energy
  apply (evenWave_meas a.atom).comp measurable_snd |>.mul
  fun_prop

theorem atOdd_meas{k:ℕ}(a:Tagged k):
    Measurable(fun z:(Fin k→R4)×OddMode=>atOdd z.1 a z.2):=by
  unfold atOdd positivePhase energy
  apply (oddWave_meas a.atom).comp measurable_snd |>.mul
  fun_prop

theorem openSymAlt_meas{k:ℕ}(l:List(Tagged k))(s t:ℕ):
    Measurable(fun z:(Fin k→R4)×Sector s t=>openSymAlt z.1 l s t z.2):=by
  unfold openSymAlt
  split_ifs
  · apply Measurable.mul
    · apply Measurable.finset_sum
      intro π _
      apply Measurable.finset_prod
      intro i _
      exact (atEven_meas _).comp (by fun_prop)
    · apply Measurable.finset_sum
      intro π _
      apply Measurable.const_smul
      apply Measurable.finset_prod
      intro i _
      exact (atOdd_meas _).comp (by fun_prop)
  · exact measurable_const
  · exact measurable_const

/-- Evaluate all retained/paired alternatives directly. Keeping a
fixed list of retained legs in an accumulator makes the dependence
on x manifestly a finite measurable recursion. -/
def openEval{k:ℕ}(x:Fin k→R4)(s t:ℕ)(p:Sector s t)
    (n:ℕ)(acc:List(Tagged k))(l:List(Tagged k)):ℂ:=
  match n,l with
  | 0,l=>if l.isEmpty then openSymAlt x acc s t p else 0
  | _+1,[]=>openSymAlt x acc s t p
  | n+1,a::l=>
    openEval x s t p n(acc++[a])l+
      ∑ j:Fin l.length,pairTermCoeff x a l j*
        openEval x s t p n acc(l.take j.val++l.drop(j.val+1))

theorem openEval_exact{k:ℕ}(x:Fin k→R4)(s t:ℕ)(p:Sector s t)
    (n:ℕ)(acc l:List(Tagged k)):
    openEval x s t p n acc l=
      ((internalTerms x n l).map(fun T=>T.c*openSymAlt x(acc++T.legs)s t p)).sum:=by
  induction n generalizing acc l with
  | zero=>cases l<;>simp[openEval,internalTerms]
  | succ n ih=>
    cases l with
    | nil=>simp[openEval,internalTerms]
    | cons a l=>
      unfold openEval
      simp only[internalTerms,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        retainLeg]
      rw[ih]
      simp only[List.append_assoc,List.singleton_append]
      congr 1
      simp only[List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,List.map_map,
        Function.comp_def,mul_assoc]
      apply Finset.sum_congr rfl
      intro j _
      rw[ih,←List.sum_map_mul_left]

theorem pairTermCoeff_meas{k:ℕ}(a:Tagged k)(l:List(Tagged k))(j:Fin l.length):
    Measurable(fun x=>pairTermCoeff x a l j):=by
  unfold pairTermCoeff
  split
  · exact measurable_const.mul ((pairKernel_meas _ _).comp(by fun_prop))
  · exact measurable_const

theorem openEval_meas{k:ℕ}(s t n:ℕ)(acc l:List(Tagged k)):
    Measurable(fun z:(Fin k→R4)×Sector s t=>openEval z.1 s t z.2 n acc l):=by
  induction n generalizing acc l with
  | zero=>cases l<;>simp[openEval,openSymAlt_meas]
  | succ n ih=>
    cases l with
    | nil=>exact openSymAlt_meas acc s t
    | cons a l=>
      unfold openEval
      exact (ih (acc++[a])l).add (Measurable.finset_sum _ fun j _=>
        ((pairTermCoeff_meas a l j).comp measurable_fst).mul (ih acc _))

theorem pointWordAmp_meas{k:ℕ}(w:Fin k→FreeMonoid Factor)(s t:ℕ):
    Measurable(fun z:(Fin k→R4)×Sector s t=>pointWordAmp z.1 w s t z.2):=by
  simp_rw[pointWordAmp,←show ∀ x p,
      openEval x s t p(taggedWord w).length[](taggedWord w)=
       ((internalTerms x(taggedWord w).length(taggedWord w)).map
         (fun T=>T.c*openSymAlt x T.legs s t p)).sum by
       intro x p;simpa using openEval_exact x s t p _ [] _]
  exact openEval_meas _ _ _ [] _

theorem pointLabelAmp_joint_meas{k:ℕ}(V:Fin k→Label)(s t:ℕ):
    Measurable(fun z:(Fin k→E4)×Sector s t=>pointLabelAmp z.1 V s t z.2):=by
  unfold pointLabelAmp pointRawAmp
  apply Measurable.finset_sum
  intro w _
  exact measurable_const.mul((pointWordAmp_meas w s t).comp(by
    apply measurable_prodMk;· apply measurable_pi_lambda;intro i;unfold oldCoords;fun_prop
    · exact measurable_snd))

theorem wordAmp_meas(F:Wd)(s t:ℕ):Measurable(wordAmp F s t):=by
  unfold wordAmp
  have h:Measurable(fun z:Sector s t×(Fin F.length→E4)=>
      pointLabelAmp z.2(fun i=>(F.get i).1)s t z.1*
        ∏ i,(F.get i).2(z.2 i)):=by
    exact ((pointLabelAmp_joint_meas (fun i=>(F.get i).1)s t).comp measurable_swap).mul
      (by apply Measurable.finset_prod;intro i _;fun_prop)
  exact h.stronglyMeasurable.integral_prod_right.measurable

#print axioms LinearJets.RadialGaussian.pointWordAmp_meas
#print axioms LinearJets.RadialGaussian.wordAmp_meas
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
open FreePermutationGramLite

theorem permWeight_norm {t:ℕ}(π:Equiv.Perm(Fin t)):‖permWeight true π‖=1:=by
  have h:permWeight true π*permWeight true π=1:=FreeExteriorProbeLite.permWeight_sq π
  have e:=congrArg norm h
  simp only[norm_mul,norm_one] at e
  nlinarith[norm_nonneg(permWeight true π)]

theorem openSymAlt_relabel{k:ℕ}(x:Fin k→R4)(l:List(Tagged k))(s t:ℕ)
    (p:Sector s t)(σ:Equiv.Perm(Fin s))(τ:Equiv.Perm(Fin t)):
    openSymAlt x l s t(sectorPerm σ τ p)=permWeight true τ*openSymAlt x l s t p:=by
  unfold openSymAlt
  split_ifs with he ho
  · let E:=fun π:Equiv.Perm(Fin s)=>∏ i:Fin s,
      atEven x((evenLegs l).get(Fin.cast he.symm i))(p.1(π i))
    let O:=fun π:Equiv.Perm(Fin t)=>∏ i:Fin t,
      atOdd x((oddLegs l).get(Fin.cast ho.symm i))(p.2(π i))
    have e:(∑ π:Equiv.Perm(Fin s),E(σ*π))=∑ π:Equiv.Perm(Fin s),E π:=
      Fintype.sum_equiv(Equiv.mulLeft σ)_ _ (fun _=>rfl)
    have o:(∑ π:Equiv.Perm(Fin t),permWeight true π*O(τ*π))=
        permWeight true τ*(∑ π:Equiv.Perm(Fin t),permWeight true π*O π):=by
      have sign (π:Equiv.Perm(Fin t)):permWeight true π=
          permWeight true τ*permWeight true(τ*π):=by
        rw[permWeight_mul,←mul_assoc,FreeExteriorProbeLite.permWeight_sq,one_mul]
      calc
        _=∑ π:Equiv.Perm(Fin t),permWeight true τ*
            (permWeight true(τ*π)*O(τ*π)):=by
          apply Finset.sum_congr rfl
          intro π _
          rw[←mul_assoc,←sign π]
        _=_:=by
          rw[←Finset.mul_sum]
          congr 1
          exact Fintype.sum_equiv(Equiv.mulLeft τ)_ _ (fun _=>rfl)
    simpa[sectorPerm,Function.comp_apply,E,O,permWeight,Int.cast_smul_eq_zsmul,
      Equiv.Perm.mul_apply,mul_comm,mul_assoc,mul_left_comm] using
      congrArg₂ (·*·) e o
  · simp
  · simp

theorem pointWordAmp_relabel{k:ℕ}(x:Fin k→R4)(w:Fin k→FreeMonoid Factor)(s t:ℕ)
    (p:Sector s t)(σ:Equiv.Perm(Fin s))(τ:Equiv.Perm(Fin t)):
    pointWordAmp x w s t(sectorPerm σ τ p)=permWeight true τ*pointWordAmp x w s t p:=by
  unfold pointWordAmp
  simp_rw[openSymAlt_relabel,mul_left_comm,←List.sum_map_mul_left]

theorem wordAmp_relabel(F:Wd)(s t:ℕ)(p:Sector s t)
    (σ:Equiv.Perm(Fin s))(τ:Equiv.Perm(Fin t)):
    wordAmp F s t(sectorPerm σ τ p)=permWeight true τ*wordAmp F s t p:=by
  unfold wordAmp pointLabelAmp pointRawAmp
  simp_rw[pointWordAmp_relabel,mul_left_comm,←Finset.mul_sum,←mul_assoc]
  rw[integral_const_mul]

theorem combinedAmp_normSym{n:ℕ}(c:Fin n→ℂ)(F:Fin n→Wd)(s t:ℕ):
    sectorNormSym(combinedAmp c F s t):=by
  intro σ τ p
  unfold combinedAmp
  simp_rw[wordAmp_relabel,mul_left_comm,←Finset.mul_sum,norm_mul,permWeight_norm,one_mul]

theorem combinedAmp_meas{n:ℕ}(c:Fin n→ℂ)(F:Fin n→Wd)(s t:ℕ):
    Measurable(combinedAmp c F s t):=
  Measurable.finset_sum _ fun i _=>measurable_const.mul(wordAmp_meas(F i)s t)

/-- Actual L² of combined amplitude from its already checked literal
cross Gram integrability; no extra state regularity hypothesis. -/
theorem combinedAmp_L2(o:Ops)(H:OpenAmplitudeSource o){n:ℕ}
    (c:Fin n→ℂ)(F:Fin n→Wd)(hF:∀i,Positive(F i))(s t:ℕ):
    Integrable(fun p=>‖combinedAmp c F s t p‖^2)(sectorMeasure s t):=by
  have h(i j:Fin n):Integrable(fun p=>
      conj(c i)*c j*(conj(wordAmp(F i)s t p)*wordAmp(F j)s t p))(sectorMeasure s t):=
    (H.integral _ _(hF i)(hF j)s t).const_mul _
  have hsum:=integrable_finsetSum Finset.univ fun i _=>
    integrable_finsetSum Finset.univ fun j _=>h i j
  have eq(p:Sector s t):
      ∑ i:Fin n,∑ j:Fin n,conj(c i)*c j*(conj(wordAmp(F i)s t p)*wordAmp(F j)s t p)=
        (‖combinedAmp c F s t p‖^2:ℂ):=by
    unfold combinedAmp
    rw[←Complex.normSq_eq_norm_sq,←Complex.conj_mul]
    simp only[map_sum,map_mul]
    simp_rw[Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (Complex.reCLM.integrable_comp hsum).congr
    (Filter.Eventually.of_forall fun p=>by simp[eq])

#print axioms LinearJets.RadialGaussian.wordAmp_relabel
#print axioms LinearJets.RadialGaussian.combinedAmp_L2
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian

theorem evenWeighted_integrable(β:ℝ)(hβ:0<β)(a:Factor):
    Integrable(fun p:EvenMode=>‖evenWave p.1 a p.2‖^2*
      Real.exp(-β*energy p.1)/energy p.1)evenModeMeasure:=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · let Q:=2*ds.length+1
    let e:=fun p:EvenMode=>32*dampPower Q β p.1
    have eInt:Integrable e evenModeMeasure:=by
      unfold evenModeMeasure e
      exact ((dampPower_integrable Q β hβ).const_mul 32).prod_const _ (by simp)
    apply eInt.mono'
    · exact ((evenWave_meas (.curv ds ρ σ,c)).norm.pow_const 2 |>.mul
        (by unfold energy;fun_prop) |>.div (by unfold energy;fun_prop)).aestronglyMeasurable
    · have hp:∀ᵐp:EvenMode∂evenModeMeasure,p.1≠0:=quasiMeasurePreserving_fst.ae
        (by rw[ae_iff];simp[shellMeasure])
      filter_upwards[hp] with p hp
      rw[Real.norm_eq_abs,abs_of_nonneg(by positivity)]
      unfold evenWave e dampPower
      split
      · rw[norm_mul,mul_pow]
        calc
          _≤ (energy p.1)^(2*ds.length)*(32*energy p.1)*
            Real.exp(-β*energy p.1)/energy p.1:=by
              rw[pow_mul];gcongr
              · exact derivativeWave_bound _ _
              · exact curvatureWave_sq_bound _ hp _ _ _
          _=_:=by unfold Q;rw[pow_succ];ring
      · simp;positivity
  · simp[evenWave]

theorem oddWeighted_integrable(β:ℝ)(hβ:0<β)(a:Factor):
    Integrable(fun p:OddMode=>‖oddWave p.1 a p.2‖^2*
      Real.exp(-β*energy p.1)/energy p.1)oddModeMeasure:=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · simp[oddWave]
  · let Q:=2*ds.length
    let e:=fun p:OddMode=>2*dampPower Q β p.1
    have eInt:Integrable e oddModeMeasure:=by
      unfold oddModeMeasure e
      exact ((dampPower_integrable Q β hβ).const_mul 2).prod_const _ (by simp)
    apply eInt.mono'
    · exact ((oddWave_meas (.gluino ds α,c)).norm.pow_const 2 |>.mul
        (by unfold energy;fun_prop) |>.div (by unfold energy;fun_prop)).aestronglyMeasurable
    · have hp:∀ᵐp:OddMode∂oddModeMeasure,p.1≠0:=quasiMeasurePreserving_fst.ae
        (by rw[ae_iff];simp[shellMeasure])
      filter_upwards[hp] with p hp
      rw[Real.norm_eq_abs,abs_of_nonneg(by positivity)]
      unfold oddWave e dampPower
      split
      · rw[norm_mul,mul_pow]
        calc
          _≤ (energy p.1)^(2*ds.length)*2*Real.exp(-β*energy p.1)/energy p.1:=by
              rw[pow_mul];gcongr
              · exact derivativeWave_bound _ _
              · exact spinorWave_sq_bound _ hp _ _
          _=_:=by unfold Q;ring
      · simp;positivity

theorem evenInsertWeighted_integrable(β:ℝ)(hβ:0<β)(a:Factor)(x:E4)(star:Bool):
    Integrable(fun p:EvenMode=>‖(if star then evenStarInsertionWave else evenInsertionWave)a x p‖^2*
      Real.exp(-β*energy p.1)/energy p.1)evenModeMeasure:=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · cases star <;>
      simpa[evenStarInsertionWave,evenInsertionWave,norm_mul,spatialPhase_norm,
        LatticeDag.Symmetry.sign_norm] using evenWeighted_integrable β hβ (.curv ds ρ σ,c)
  · cases star <;> simp[evenStarInsertionWave,evenInsertionWave,evenWave]

theorem oddInsertWeighted_integrable(β:ℝ)(hβ:0<β)(a:Factor)(x:E4)(star:Bool):
    Integrable(fun p:OddMode=>‖(if star then oddStarInsertionWave else oddInsertionWave)a x p‖^2*
      Real.exp(-β*energy p.1)/energy p.1)oddModeMeasure:=by
  rcases a with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · cases star <;>simp[oddStarInsertionWave,oddInsertionWave,oddWave]
  · cases star
    · simpa[oddInsertionWave,norm_mul,spatialPhase_norm] using oddWeighted_integrable β hβ (.gluino ds α,c)
    · fin_cases α <;>
        simp[oddStarInsertionWave,reflectionSpin_explicit,Fin.sum_univ_four,
          LatticeDag.Symmetry.sign_norm,oddInsertionWave,spatialPhase_norm,norm_mul] <;>
        exact oddWeighted_integrable β hβ (.gluino ds _,c)

theorem rosterMode_meas(l:List Factor)(x:E4)(star:Bool):
    Measurable(rosterMode l x star):=by
  unfold rosterMode
  apply Measurable.mul
  · apply Measurable.finset_prod
    intro i _
    cases star
    · simp only[if_false,evenInsertionWave]
      apply ((evenWave_meas _).comp(by fun_prop)).mul
      unfold spatialPhase;fun_prop
    · unfold evenStarInsertionWave
      cases ((evenRoster l).get i).1 <;>simp
      all_goals unfold evenInsertionWave;fun_prop
  · apply Measurable.finset_prod
    intro j _
    cases star
    · simp only[if_false,oddInsertionWave]
      apply ((oddWave_meas _).comp(by fun_prop)).mul
      unfold spatialPhase;fun_prop
    · unfold oddStarInsertionWave
      cases ((oddRoster l).get j).1 <;>simp
      all_goals unfold oddInsertionWave;fun_prop

theorem rosterMoment_integrable(l:List Factor)(x:E4)(star:Bool)(β:ℝ)(hβ:0<β):
    Integrable(fun q=>‖rosterMode l x star q‖^2/
      removalWeight(evenRoster l).length(oddRoster l).length β q)
      (sectorMeasure(evenRoster l).length(oddRoster l).length):=by
  have hE:=integrable_fintype_prod(fun i:Fin(evenRoster l).length=>
    evenInsertWeighted_integrable β hβ ((evenRoster l).get i)x star)
  have hO:=integrable_fintype_prod(fun j:Fin(oddRoster l).length=>
    oddInsertWeighted_integrable β hβ ((oddRoster l).get j)x star)
  -- Exact product normalization; no issue with division at zero because
  -- totalized field division distributes over product as used earlier.
  simpa[rosterMode,removalWeight,momentumProduct,particleEnergy,sectorMeasure,norm_mul,mul_pow,
    norm_prod,←Finset.prod_pow,Real.exp_add,Real.exp_sum,←Finset.prod_div_distrib,
    ←Finset.prod_mul_distrib,Real.exp_neg,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    hE.mul_prod hO

theorem actual_ann_inputs(o:Ops)(H:OpenAmplitudeSource o):AnnInputRegularity:=by
  constructor
  intro l star x β hβ n c F hF r s
  refine⟨combinedAmp_normSym c F _ _,combinedAmp_meas c F _ _,
    combinedAmp_L2 o H c F hF _ _,rosterMode_meas l x star,?_,
    rosterMoment_integrable l x star β hβ⟩
  filter_upwards[positiveMomentum_ae (evenRoster l).length(oddRoster l).length] with q hq
  unfold removalWeight momentumProduct
  exact mul_pos (mul_pos(Finset.prod_pos(fun i _=>energy_pos _ (hq.1 i)))
    (Finset.prod_pos(fun j _=>energy_pos _ (hq.2 j))))(Real.exp_pos _)

#print axioms LinearJets.RadialGaussian.rosterMoment_integrable
#print axioms LinearJets.RadialGaussian.actual_ann_inputs
end LinearJets.RadialGaussian
