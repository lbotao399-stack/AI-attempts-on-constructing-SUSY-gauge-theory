import FreeInsertionSector
import FreeFiniteSectorCSLite

/-! Assemble the actual finite normal-Wick insertion bound from
single mixed-sector annihilator inequalities. The only analytic
premises are concrete finite amplitude integrability and the
literal normal insertion identity, not an assumed operator acting
on a reconstructed Hilbert domain. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.FieldNodes
namespace LinearJets.RadialGaussian

theorem sectorNormSq_nonneg(s t:ℕ)(A:Sector s t→ℂ):0≤sectorNormSq s t A:=
  mul_nonneg(sectorWeight_nonneg _ _)(integral_nonneg(fun _=>sq_nonneg _))

theorem sector_inner_sq_bound(s t:ℕ)(A B:Sector s t→ℂ)
    (hA:AEStronglyMeasurable A(sectorMeasure s t))
    (hB:AEStronglyMeasurable B(sectorMeasure s t))
    (hiA:Integrable(fun p=>‖A p‖^2)(sectorMeasure s t))
    (hiB:Integrable(fun p=>‖B p‖^2)(sectorMeasure s t)):
    ‖sectorInner s t A B‖^2≤sectorNormSq s t A*sectorNormSq s t B:=by
  unfold sectorInner sectorNormSq
  rw[norm_mul,mul_pow,Complex.norm_real,abs_of_nonneg(sectorWeight_nonneg _ _)]
  have h:=mul_le_mul_of_nonneg_left
    (FreeWeightedIntegralCSLite.unweighted_cs(sectorMeasure s t)A B hA hB hiA hiB)
    (sq_nonneg(sectorWeight s t))
  convert h using 1<;>ring

theorem combinedAmp_zero {n:ℕ}(c:Fin n→ℂ)(F:Fin n→Wd)
    (s t:ℕ)(h:rosterBound F<s+t):combinedAmp c F s t=0:=by
  funext p
  apply Finset.sum_eq_zero
  intro i _
  rw[wordAmp_zero _ _ _ _ ((rosterBound_le F i).trans_lt h),mul_zero]

/-- Exact state norm in actual finite open-amplitude sectors, with any
common upper bound at least the rosterBound. -/
theorem combinedAmp_norm {n:ℕ}(o:Ops)(h:OpenAmplitudeSource o)
    (c:Fin n→ℂ)(F F':Fin n→Wd)(hf:∀i,Positive(F i)∧Reflected o(F i)(F' i))
    (N:ℕ)(hN:rosterBound F≤N):
    (form SLabels c c F' F).re=
      ∑ j:Fin(N+1)×Fin(N+1),sectorNormSq j.1.val j.2.val
        (combinedAmp c F j.1.val j.2.val):=by
  have hr(i:Fin n):maxWordFactors(F i)≤N:=(rosterBound_le F i).trans hN
  unfold form
  simp_rw[h.gram(F _)(F' _)(hf _).1(hf _).2(F _)(hf _).1 N(hr _)(hr _)]
  -- finite sum rearrangement into independent sector Grams
  simp only[FreeOpenAmplitudeGramLite.gram,Fin.isValue,if_true,if_false]
  simp_rw[Finset.mul_sum]
  rw[Finset.sum_comm]
  simp_rw[Finset.sum_comm]
  simp only[←Finset.sum_mul]
  change Complex.reAddGroupHom _=_
  rw[map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e:=FreeOpenAmplitudeGramLite.gram_integral(sectorMeasure j.1.val j.2.val)
    (fun i=>wordAmp(F i)j.1.val j.2.val)c
    (fun i k=>h.integral _ _(hf i).1(hf k).1 _ _)
  simp only[sectorNormSq,combinedAmp]
  rw[←e]
  simp[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

/-- The shifted degree roster κ+r may run beyond N, but extra
coordinates are literally zero because the raw word has too few
factors. Shift is injective on the retained roster. -/
theorem shiftedSectorNorm_le {n:ℕ}(c:Fin n→ℂ)(F:Fin n→Wd)
    (κ λ N:ℕ)(hN:rosterBound F≤N):
    (∑ r:Fin(N+1),∑ t:Fin(N+1),sectorNormSq(κ+r.val)(λ+t.val)
      (combinedAmp c F(κ+r.val)(λ+t.val)))≤
      ∑ j:Fin(N+1)×Fin(N+1),sectorNormSq j.1.val j.2.val
        (combinedAmp c F j.1.val j.2.val):=by
  classical
  let A:=fun s t=>sectorNormSq s t(combinedAmp c F s t)
  have zero_out(s t:ℕ)(h:s>N∨t>N):A s t=0:=by
    have hst:rosterBound F<s+t:=by omega
    simp[A,combinedAmp_zero _ _ _ _ hst,sectorNormSq]
  let T:Finset(ℕ×ℕ):=(Finset.range(N+1)).product(Finset.range(N+1))
  let q:ℕ×ℕ→ℕ×ℕ:=fun p=>(κ+p.1,λ+p.2)
  have injective:Function.Injective q:=by
    intro p p' h
    exact Prod.ext(Nat.add_left_cancel(congrArg Prod.fst h))
      (Nat.add_left_cancel(congrArg Prod.snd h))
  change (∑ r:Fin(N+1),∑ t:Fin(N+1),A(κ+r.val)(λ+t.val))≤_
  rw[←Fintype.sum_prod_type]
  rw[←Finset.sum_fin_eq_sum_range]
  -- Convert the shifted sum into its injective image intersected
  -- with T; all omitted terms zero, all remaining terms ≥0.
  have e:(∑ p∈T,A(q p).1(q p).2)=(∑ p∈T.image q,A p.1 p.2):=
    (Finset.sum_image injective.injOn).symm
  rw[e]
  rw[←Finset.sum_filter_add_sum_filter_not (T.image q) (fun p=>p∈T)]
  have hzero:(∑ p∈(T.image q).filter(fun p=>p∉T),A p.1 p.2)=0:=by
    apply Finset.sum_eq_zero
    intro p hp
    have h:=Finset.mem_filter.mp hp
    apply zero_out
    simpa[T,Finset.mem_product,Finset.mem_range,not_and_or] using h.2
  rw[hzero,add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun p _ _=>sectorNormSq_nonneg _ _ _)

/-- Form of the actual per-roster annihilator inequality after
combining moment factors and ordered distinct heat estimate.
The exponent is exactly the engineering half-weight; no external
state size appears in the constant. -/
def ActualRosterHeatBound:Prop:=
  ∀ l:List Factor,∀ star:Bool,∃ C:ℝ,0≤C∧
  ∀ x:E4,∀β>0,∀ n (c:Fin n→ℂ)(F:Fin n→Wd),(∀i,Positive(F i))→
  ∀ r s,
    let ce:=(evenRoster l).length
    let co:=(oddRoster l).length
    let A:=combinedAmp c F (ce+r)(co+s)
    sectorNormSq r s(annihilateHeat β(rosterMode l x star)A)≤
      C/β^wordWeight l*sectorNormSq(ce+r)(co+s)A

/-- Exact L² regularity of annihilated amplitude functions; supplied
by the fixed-wave product majorants and weighted heat argument. -/
def ActualAnnihilatedRegularity:Prop:=
  ∀ l:List Factor,∀star:Bool,∀ x:E4,∀β>0,∀ n(c:Fin n→ℂ)(F:Fin n→Wd),
    (∀i,Positive(F i))→∀r s,
      let ce:=(evenRoster l).length
      let co:=(oddRoster l).length
      let A:=annihilateHeat β(rosterMode l x star)(combinedAmp c F(ce+r)(co+s))
      AEStronglyMeasurable A(sectorMeasure r s)∧
        Integrable(fun p=>‖A p‖^2)(sectorMeasure r s)

/-- For actual finite amplitudes the one-term insertion bound follows
from sector Cauchy–Schwarz and monotonicity of heat distance. -/
theorem normal_term_of_roster(o:Ops)(h:OpenAmplitudeSource o)
    (hHeat:ActualRosterHeatBound)(hReg:ActualAnnihilatedRegularity):
    NormalInsertionBound o:=by
  intro l
  -- Finite split family allows one uniform maximum constant,
  -- both sides depend only on the insertion monomial.
  choose C hC hbound using hHeat
  let W:=wordWeight l
  let csplit: (Fin l.length→Bool)→ℝ:=fun s=>
    Real.sqrt(C(selectFactors l s true)false*
      C((selectFactors l s false).reverse)true)*(2:ℝ)^((W+1)/2)
  let C0:ℝ:=∑ s:Fin l.length→Bool,csplit s
  have hc0:0≤C0:=Finset.sum_nonneg(fun _ _=>by unfold csplit;positivity)
  refine⟨C0,hc0,fun s ε hε hε1 x hx n m c d F F' K K' hf hk=>?_⟩
  let L:=selectFactors l s true
  let R:=(selectFactors l s false).reverse
  let N:=max(rosterBound F)(rosterBound K)
  let jR:=fun j:Fin(N+1)×Fin(N+1)=>
    annihilateHeat (ε+x 0)(rosterMode L x false)
      (combinedAmp c F ((evenRoster L).length+j.1.val)((oddRoster L).length+j.2.val))
  let jK:=fun j:Fin(N+1)×Fin(N+1)=>
    annihilateHeat (ε-x 0)(rosterMode R x true)
      (combinedAmp d K ((evenRoster R).length+j.1.val)((oddRoster R).length+j.2.val))
  have hp:0<ε+x 0:=by linarith[(abs_le.mp hx).1]
  have hm:0<ε-x 0:=by linarith[(abs_le.mp hx).2]
  have hminp:ε/2≤ε+x 0:=by linarith[(abs_le.mp hx).1]
  have hminm:ε/2≤ε-x 0:=by linarith[(abs_le.mp hx).2]
  have hposF:∀i,Positive(F i):=fun i=>(hf i).1
  have hposK:∀i,Positive(K i):=fun i=>(hk i).1
  let a:=fun j:Fin(N+1)×Fin(N+1)=>sectorNormSq
    ((evenRoster L).length+j.1.val)((oddRoster L).length+j.2.val)
      (combinedAmp c F _ _)
  let b:=fun j:Fin(N+1)×Fin(N+1)=>sectorNormSq
    ((evenRoster R).length+j.1.val)((oddRoster R).length+j.2.val)
      (combinedAmp d K _ _)
  let z:=fun j:Fin(N+1)×Fin(N+1)=>sectorInner j.1.val j.2.val (jR j)(jK j)
  have hi (j:Fin(N+1)×Fin(N+1)):‖z j‖^2≤
      (C L false/(ε+x 0)^wordWeight L)*a j*
        ((C R true/(ε-x 0)^wordWeight R)*b j):=by
    obtain⟨mL,iL⟩:=hReg L false x _ hp n c F hposF j.1.val j.2.val
    obtain⟨mR,iR⟩:=hReg R true x _ hm m d K hposK j.1.val j.2.val
    exact (sector_inner_sq_bound _ _ _ _ mL mR iL iR).trans
      (mul_le_mul (hbound L false x _ hp n c F hposF _ _)
        (hbound R true x _ hm m d K hposK _ _)
        (sectorNormSq_nonneg _ _ _) (by positivity))
  have hs:=FreeFiniteSectorCSLite.scaled_sum_norm_sq_le z a b
    (fun _=>sectorNormSq_nonneg _ _ _)(fun _=>sectorNormSq_nonneg _ _ _)
    (C L false/(ε+x 0)^wordWeight L)(C R true/(ε-x 0)^wordWeight R)
    (by positivity)(by positivity)hi
  -- Shifted sector sums are bounded by the full actual OS norms.
  have ea:=shiftedSectorNorm_le c F (evenRoster L).length(oddRoster L).length N
    (le_max_left _ _)
  have eb:=shiftedSectorNorm_le d K (evenRoster R).length(oddRoster R).length N
    (le_max_right _ _)
  rw[←combinedAmp_norm o h c F F' hf N(le_max_left _ _)] at ea
  rw[←combinedAmp_norm o h d K K' hk N(le_max_right _ _)] at eb
  have eweight:wordWeight L+wordWeight R=W:=by
    -- selectFactors partitions the literal constituent positions;
    -- reversal preserves the sum of weights.
    simp[W,L,R,selectFactors,wordWeight,List.map_filterMap,List.sum_reverse]
  have eSign:‖normalOrderSign l s‖=1:=by simp[normalOrderSign]
  have hsq:‖normalTerm c d F K l s ε x‖^2≤
      (csplit s/ε^((W+1)/2))^2*
      (form SLabels c c F' F).re*(form SLabels d d K' K).re:=by
    -- exact positive heat distance bound β±≥ε/2 and integer ceiling:
    -- ε^W≥ε^(2 ceil(W/2)) on 0<ε≤1.
    unfold normalTerm
    rw[norm_mul,eSign,one_mul,←Fintype.sum_prod_type]
    apply hs.trans
    have ep:(ε/2)^wordWeight L≤(ε+x 0)^wordWeight L:=
      pow_le_pow_left₀(by positivity)hminp _
    have em:(ε/2)^wordWeight R≤(ε-x 0)^wordWeight R:=
      pow_le_pow_left₀(by positivity)hminm _
    have a0:0≤(form SLabels c c F' F).re:=
      actual_reflection_positive o h n c F F'(fun i=>(hf i).1)(fun i=>(hf i).2)
    have b0:0≤(form SLabels d d K' K).re:=
      actual_reflection_positive o h m d K K'(fun i=>(hk i).1)(fun i=>(hk i).2)
    calc
      _≤ (C L false/(ε/2)^wordWeight L)*(C R true/(ε/2)^wordWeight R)*
          (form SLabels c c F' F).re*(form SLabels d d K' K).re:=by
        gcongr
      _≤_:=by
        rw[mul_assoc,←mul_assoc(C L false/(ε/2)^wordWeight L),
          div_mul_div_comm,←pow_add,eweight]
        have exp:W≤2*((W+1)/2):=by omega
        have ehalf:(ε/2)^(2*((W+1)/2))≤(ε/2)^W:=
          pow_le_pow_right_of_le_one (by positivity)(by linarith)exp
        have nc:0≤C L false*C R true:=mul_nonneg(hC _ _)(hC _ _)
        have le:=div_le_div_of_nonneg_left nc (by positivity) ehalf
        have q:(C L false*C R true)/(ε/2)^(2*((W+1)/2))=
          (csplit s/ε^((W+1)/2))^2:=by
          unfold csplit L R
          rw[div_pow,mul_pow,Real.sq_sqrt nc,←pow_mul,pow_add]
          field_simp[hε.ne'];ring
        rw[←q]
        gcongr
  have a0:=actual_reflection_positive o h n c F F'(fun i=>(hf i).1)(fun i=>(hf i).2)
  have b0:=actual_reflection_positive o h m d K K'(fun i=>(hk i).1)(fun i=>(hk i).2)
  have ans:=FreeFiniteSectorCSLite.sqrt_bound_of_sq _ _ _ _ (by positivity) a0 b0 hsq
  have hh:csplit s≤C0:=Finset.single_le_sum (fun _ _=>by unfold csplit;positivity)
    (Finset.mem_univ s)
  exact ans.trans (by gcongr)

#print axioms LinearJets.RadialGaussian.normal_term_of_roster
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem actual_operator_bound_from_insertion(o:Ops)(h:OpenAmplitudeSource o)
    (I:ActualInsertionIdentity o)(H:NormalInsertionBound o):
    OperatorBound SLabels o:=by
  intro V
  choose C hC hterm using H
  obtain⟨L,hL,T,hL1⟩:=schwartz_L1_bound
  let coeff:=coefficients(RadialRaw.expand(rawRepresentative V))
  let N:ℕ:=coeff.support.sup fun w=>(wordWeight w.toList+1)/2
  let B:ℝ:=∑ w∈coeff.support,
      ‖coeff w‖*((2:ℝ)^w.toList.length)*C w.toList
  have hB:0≤B:=Finset.sum_nonneg(fun _ _=>by positivity)
  refine⟨N,B*L,T,fun ε hε hε1 g hg htime n m c d F F' E K K' E' hf hk=>?_⟩
  have eq:=I V ε hε hε1 g hg htime n m c d F F' E K K' E' hf hk
  rw[eq]
  have hPF:∀i,Positive(F i)∧Reflected o(F i)(F' i):=fun i=>⟨(hf i).1,(hf i).2.1⟩
  have hPK:∀j,Positive(K j)∧Reflected o(K j)(K' j):=fun j=>⟨(hk j).1,(hk j).2.1⟩
  let A:=Real.sqrt(form SLabels c c F' F).re
  let D:=Real.sqrt(form SLabels d d K' K).re
  have hA:0≤A:=Real.sqrt_nonneg _
  have hD:0≤D:=Real.sqrt_nonneg _
  have bound(x:E4)(hx:x∈tsupport g):
      ‖fullInsertionKernel c d F K V ε x‖≤B/ε^N*A*D:=by
    have xt:=htime x hx
    unfold fullInsertionKernel
    calc
      _≤∑ w∈coeff.support,‖coeff w‖*
        ∑ s:Fin w.toList.length→Bool,‖normalTerm c d F K w.toList s ε x‖:=by
        refine(norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro w hw
        rw[norm_mul]
        exact mul_le_mul_of_nonneg_left(norm_sum_le _ _)(norm_nonneg _)
      _≤∑ w∈coeff.support,‖coeff w‖*
        ∑ s:Fin w.toList.length→Bool,C w.toList/ε^N*A*D:=by
        apply Finset.sum_le_sum
        intro w hw
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Finset.sum_le_sum
        intro s _
        have e:=hterm w.toList s ε hε hε1 x xt n m c d F F' K K' hPF hPK
        have hh:(wordWeight w.toList+1)/2≤N:=Finset.le_sup hw
        have ph:ε^N≤ε^((wordWeight w.toList+1)/2):=
          pow_le_pow_right_of_le_one hε.le hε1 hh
        exact e.trans (by gcongr)
      _=_:=by
        simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
          Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul]
        unfold B
        rw[Finset.sum_div,Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro w _
        ring
  let K0:=B/ε^N*A*D
  have hK0:0≤K0:=by positivity
  have gi:Integrable(fun x:E4=>K0*‖g x‖):=g.integrable.norm.const_mul _
  have bnd:∀ᵐ x:E4 ∂volume,‖fullInsertionKernel c d F K V ε x*g x‖≤K0*‖g x‖:=
    Filter.Eventually.of_forall fun x=>by
      by_cases hx:x∈tsupport g
      · rw[norm_mul]
        exact mul_le_mul_of_nonneg_right(bound x hx)(norm_nonneg _)
      · have h0:g x=0:=image_eq_zero_of_notMem_tsupport hx
        simp[h0]
  have hInt:=norm_integral_le_of_norm_le gi bnd
  rw[integral_const_mul] at hInt
  apply hInt.trans
  have e:=mul_le_mul_of_nonneg_left(hL1 g)hK0
  simpa[K0,A,D,mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv] using e

#print axioms LinearJets.RadialGaussian.actual_operator_bound_from_insertion
end LinearJets.RadialGaussian
