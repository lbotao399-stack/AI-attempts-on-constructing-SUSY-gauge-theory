import FreeModeBounds
import FreeWeightedIntegralCSLite
import FreeMixedEnergyChoicesLite
import FreeChosenPermLite

/-! Actual mixed-sector annihilation kernel with factorial measure.
This is the continuum L² bound needed at one normal-Wick insertion;
no global Fock Hilbert space or mass gap is used. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace LinearJets.RadialGaussian
open FreeEnergyChoicesLite FreeChosenPermLite

def joinSector{m n r s:ℕ}(q:Sector m n)(p:Sector r s):Sector(m+r)(n+s):=
  (Fin.addCases q.1 p.1,Fin.addCases q.2 p.2)

def splitSector{m n r s:ℕ}(x:Sector(m+r)(n+s)):Sector m n×Sector r s:=
  ((fun i=>x.1(i.castAdd r),fun i=>x.2(i.castAdd s)),
   (fun i=>x.1(i.natAdd m),fun i=>x.2(i.natAdd n)))

theorem split_join_sector{m n r s:ℕ}(q:Sector m n)(p:Sector r s):
    splitSector(joinSector q p)=(q,p):=by rfl

theorem join_split_sector{m n r s:ℕ}(x:Sector(m+r)(n+s)):
    joinSector(splitSector x).1(splitSector x).2=x:=by
  apply Prod.ext<;>funext i<;> refine Fin.addCases ?_ ?_ i<;>intro j<;>rfl

def sectorSplitEquiv(m n r s:ℕ):Sector(m+r)(n+s)≃ᵐ(Sector m n×Sector r s) where
  toEquiv:=
    { toFun:=splitSector
      invFun:=fun z=>joinSector z.1 z.2
      left_inv:=join_split_sector
      right_inv:=fun z=>split_join_sector z.1 z.2 }
  measurable_toFun:=by unfold splitSector;fun_prop
  measurable_invFun:=by unfold joinSector;fun_prop

/-- Measure preservation is exact finite product splitting followed by
the purely measurable middle-factor shuffle. -/
theorem sectorSplitMeasure(m n r s:ℕ):
    MeasurePreserving(sectorSplitEquiv m n r s)(sectorMeasure(m+r)(n+s))
      ((sectorMeasure m n).prod(sectorMeasure r s)):=by
  -- Split each species by finSumFinEquiv, then swap the two inner
  -- product factors using prodAssoc and measurePreserving_swap.
  let E:=fun k=>Measure.pi(fun _:Fin k=>evenModeMeasure)
  let O:=fun k=>Measure.pi(fun _:Fin k=>oddModeMeasure)
  let se:= (MeasurableEquiv.piCongrLeft(fun _:Fin(m+r)=>EvenMode)(@finSumFinEquiv m r)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi(fun _:Fin m⊕Fin r=>EvenMode))
  let so:= (MeasurableEquiv.piCongrLeft(fun _:Fin(n+s)=>OddMode)(@finSumFinEquiv n s)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi(fun _:Fin n⊕Fin s=>OddMode))
  have he:MeasurePreserving se (E(m+r))((E m).prod(E r)):=
    (measurePreserving_piCongrLeft (fun _=>evenModeMeasure) (@finSumFinEquiv m r)).symm.trans
      (measurePreserving_sumPiEquivProdPi(fun _=>evenModeMeasure))
  have ho:MeasurePreserving so (O(n+s))((O n).prod(O s)):=
    (measurePreserving_piCongrLeft (fun _=>oddModeMeasure) (@finSumFinEquiv n s)).symm.trans
      (measurePreserving_sumPiEquivProdPi(fun _=>oddModeMeasure))
  have hs:=he.prod ho
  have h1:=measurePreserving_prodAssoc (E m)(E r)((O n).prod(O s))
  have h2:MeasurePreserving
      (MeasurableEquiv.prodCongr(MeasurableEquiv.refl _)(MeasurableEquiv.prodAssoc.symm))
      ((E m).prod((E r).prod((O n).prod(O s))))
      ((E m).prod(((E r).prod(O n)).prod(O s))) :=
    (MeasurePreserving.id _).prod((measurePreserving_prodAssoc(E r)(O n)(O s)).symm)
  have h3:MeasurePreserving
      (MeasurableEquiv.prodCongr(MeasurableEquiv.refl _)
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm(MeasurableEquiv.refl _)))
      ((E m).prod(((E r).prod(O n)).prod(O s)))
      ((E m).prod(((O n).prod(E r)).prod(O s))) :=
    (MeasurePreserving.id _).prod((measurePreserving_swap).prod(MeasurePreserving.id _))
  have h4:MeasurePreserving
      (MeasurableEquiv.prodCongr(MeasurableEquiv.refl _)MeasurableEquiv.prodAssoc)
      ((E m).prod(((O n).prod(E r)).prod(O s)))
      ((E m).prod((O n).prod((E r).prod(O s)))) :=
    (MeasurePreserving.id _).prod(measurePreserving_prodAssoc _ _ _)
  have h5:MeasurePreserving(MeasurableEquiv.prodAssoc.symm)
      ((E m).prod((O n).prod((E r).prod(O s))))
      (((E m).prod(O n)).prod((E r).prod(O s))) :=
    (measurePreserving_prodAssoc _ _ _).symm
  convert (((((hs.trans h1).trans h2).trans h3).trans h4).trans h5) using 1
  funext x
  simp[sectorSplitEquiv,splitSector,se,so,MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.sumPiEquivProdPi,finSumFinEquiv]

theorem sectorJoinMeasure(m n r s:ℕ):
    MeasurePreserving(sectorSplitEquiv m n r s).symm
      ((sectorMeasure m n).prod(sectorMeasure r s))(sectorMeasure(m+r)(n+s)):=
  (sectorSplitMeasure m n r s).symm

theorem join_energy {m n r s:ℕ}(q:Sector m n)(p:Sector r s):
    particleEnergy(m+r)(n+s)(joinSector q p)=particleEnergy m n q+particleEnergy r s p:=by
  simp[particleEnergy,joinSector,Fin.sum_univ_add]
  ring

def momentumProduct(s t:ℕ)(p:Sector s t):ℝ:=
  (∏ i:Fin s,energy(p.1 i).1)*(∏ j:Fin t,energy(p.2 j).1)

def removalWeight(s t:ℕ)(β:ℝ)(q:Sector s t):ℝ:=
  momentumProduct s t q*Real.exp(β*particleEnergy s t q)

def heatDamp(s t:ℕ)(β:ℝ)(p:Sector s t):ℂ:=
  (Real.exp(-β*particleEnergy s t p):ℂ)

def annihilateHeat{m n r s:ℕ}(β:ℝ)(u:Sector m n→ℂ)
    (A:Sector(m+r)(n+s)→ℂ)(p:Sector r s):ℂ:=
  ∫ q,conj(u q)*heatDamp(m+r)(n+s)β(joinSector q p)*A(joinSector q p)
    ∂sectorMeasure m n

def removalMoment{m n:ℕ}(β:ℝ)(u:Sector m n→ℂ):ℝ:=
  ∫ q,‖u q‖^2/removalWeight m n β q ∂sectorMeasure m n

def weightedRemaining{m n r s:ℕ}(β:ℝ)(A:Sector(m+r)(n+s)→ℂ)
    (q:Sector m n)(p:Sector r s):ℝ:=
  removalWeight m n β q*Real.exp(-2*β*particleEnergy(m+r)(n+s)(joinSector q p))*
    ‖A(joinSector q p)‖^2

/-- Pointwise continuous weighted Cauchy–Schwarz, with actual
positive a.e. momentum weight. -/
theorem annihilate_point_bound{m n r s:ℕ}(β:ℝ)(u:Sector m n→ℂ)
    (A:Sector(m+r)(n+s)→ℂ)(p:Sector r s)
    (hu:AEStronglyMeasurable u(sectorMeasure m n))
    (hA:AEStronglyMeasurable(fun q=>heatDamp(m+r)(n+s)β(joinSector q p)*A(joinSector q p))
      (sectorMeasure m n))
    (hw:AEStronglyMeasurable(removalWeight m n β)(sectorMeasure m n))
    (hp:∀ᵐ q ∂sectorMeasure m n,0<removalWeight m n β q)
    (hU:Integrable(fun q=>‖u q‖^2/removalWeight m n β q)(sectorMeasure m n))
    (hV:Integrable(fun q=>weightedRemaining β A q p)(sectorMeasure m n)):
    ‖annihilateHeat β u A p‖^2≤removalMoment β u*
      ∫ q,weightedRemaining β A q p ∂sectorMeasure m n:=by
  have e (q:Sector m n):removalWeight m n β q*
      ‖heatDamp(m+r)(n+s)β(joinSector q p)*A(joinSector q p)‖^2=
      weightedRemaining β A q p:=by
    rw[norm_mul,mul_pow,heatDamp,Complex.norm_real,abs_of_nonneg(Real.exp_pos _).le,
      ←Real.exp_nat_mul]
    unfold weightedRemaining
    congr 2;ring
  have hV':Integrable(fun q=>removalWeight m n β q*
      ‖heatDamp(m+r)(n+s)β(joinSector q p)*A(joinSector q p)‖^2)(sectorMeasure m n):=by
    simpa[e] using hV
  have h:=FreeWeightedIntegralCSLite.weighted_cs (sectorMeasure m n) u
    (fun q=>heatDamp(m+r)(n+s)β(joinSector q p)*A(joinSector q p))
    (removalWeight m n β)hu hA hw hp hU hV'
  simpa[annihilateHeat,removalMoment,e,mul_assoc] using h

#print axioms LinearJets.RadialGaussian.sectorSplitMeasure
#print axioms LinearJets.RadialGaussian.annihilate_point_bound
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
def sectorPerm{s t:ℕ}(σ:Equiv.Perm(Fin s))(τ:Equiv.Perm(Fin t))
    (x:Sector s t):Sector s t:=(x.1∘σ,x.2∘τ)

theorem sectorPerm_volume{s t:ℕ}(σ:Equiv.Perm(Fin s))(τ:Equiv.Perm(Fin t)):
    MeasurePreserving(sectorPerm σ τ)(sectorMeasure s t)(sectorMeasure s t):=
  (measurePreserving_piCongrLeft(fun _=>evenModeMeasure)σ).prod
    (measurePreserving_piCongrLeft(fun _=>oddModeMeasure)τ)

theorem sectorPerm_energy{s t:ℕ}(σ:Equiv.Perm(Fin s))(τ:Equiv.Perm(Fin t))(x:Sector s t):
    particleEnergy s t(sectorPerm σ τ x)=particleEnergy s t x:=by
  unfold particleEnergy sectorPerm
  congr 1
  · exact Fintype.sum_equiv σ _ _ (fun _=>rfl)
  · exact Fintype.sum_equiv τ _ _ (fun _=>rfl)

def sectorNormSym{s t:ℕ}(A:Sector s t→ℂ):Prop:=
  ∀ σ τ x,‖A(sectorPerm σ τ x)‖=‖A x‖

def selectedWeight{m n r s:ℕ}(β:ℝ)(f:Fin m→Fin(m+r))(g:Fin n→Fin(n+s))
    (x:Sector(m+r)(n+s)):ℝ:=
  (∏ i,energy(x.1(f i)).1)*(∏ j,energy(x.2(g j)).1)*
    Real.exp (β*((∑ i,energy(x.1(f i)).1)+(∑ j,energy(x.2(g j)).1)))

def selectedWeighted{m n r s:ℕ}(β:ℝ)(A:Sector(m+r)(n+s)→ℂ)
    (f:Fin m→Fin(m+r))(g:Fin n→Fin(n+s))(x:Sector(m+r)(n+s)):ℝ:=
  selectedWeight β f g x*Real.exp(-2*β*particleEnergy(m+r)(n+s)x)*‖A x‖^2

def canonicalRemoval{m n r s:ℕ}(β:ℝ)(A:Sector(m+r)(n+s)→ℂ)
    (x:Sector(m+r)(n+s)):ℝ:=
  selectedWeighted β A (fun i=>i.castAdd r)(fun j=>j.castAdd s)x

theorem weightedRemaining_join{m n r s:ℕ}(β:ℝ)(A:Sector(m+r)(n+s)→ℂ)
    (q:Sector m n)(p:Sector r s):
    weightedRemaining β A q p=canonicalRemoval β A(joinSector q p):=by
  simp[weightedRemaining,canonicalRemoval,selectedWeighted,selectedWeight,
    removalWeight,momentumProduct,particleEnergy,joinSector,mul_assoc]

theorem selectedWeighted_eq_relabel{m n r s:ℕ}(β:ℝ)(A:Sector(m+r)(n+s)→ℂ)
    (hA:sectorNormSym A)(f:Fin m→Fin(m+r))(g:Fin n→Fin(n+s))
    (hf:f∈chosen m(m+r))(hg:g∈chosen n(n+s)):
    ∃ σ τ,∀ x,selectedWeighted β A f g x=
      canonicalRemoval β A(sectorPerm σ τ x):=by
  obtain⟨σ,hσ⟩:=extend_chosen f (by simpa[chosen] using hf)
  obtain⟨τ,hτ⟩:=extend_chosen g (by simpa[chosen] using hg)
  refine⟨σ,τ,fun x=>?_⟩
  simp[canonicalRemoval,selectedWeighted,selectedWeight,sectorPerm_energy,
    hA σ τ x,sectorPerm,hσ,hτ]

theorem selectedIntegral_eq{m n r s:ℕ}(β:ℝ)(A:Sector(m+r)(n+s)→ℂ)
    (hA:sectorNormSym A)(f:Fin m→Fin(m+r))(g:Fin n→Fin(n+s))
    (hf:f∈chosen m(m+r))(hg:g∈chosen n(n+s)):
    ∫ x,selectedWeighted β A f g x ∂sectorMeasure(m+r)(n+s)=
      ∫ x,canonicalRemoval β A x ∂sectorMeasure(m+r)(n+s):=by
  obtain⟨σ,τ,he⟩:=selectedWeighted_eq_relabel β A hA f g hf hg
  calc
    _=∫ x,canonicalRemoval β A(sectorPerm σ τ x) ∂sectorMeasure(m+r)(n+s):=
      integral_congr_ae(Filter.Eventually.of_forall he)
    _=_:=(sectorPerm_volume σ τ).integral_comp
      ((MeasurableEquiv.piCongrLeft(fun _:Fin(m+r)=>EvenMode)σ).prodCongr
        (MeasurableEquiv.piCongrLeft(fun _:Fin(n+s)=>OddMode)τ)).measurableEmbedding _

theorem sumSelected_bound{m n r s:ℕ}(β:ℝ)(hβ:0<β)
    (A:Sector(m+r)(n+s)→ℂ)(x:Sector(m+r)(n+s)):
    (∑ f∈chosen m(m+r),∑ g∈chosen n(n+s),selectedWeighted β A f g x)≤
      (((m.factorial:ℝ)*(n.factorial:ℝ))/β^(m+n))*‖A x‖^2:=by
  let ω:=fun i:Fin(m+r)=>energy(x.1 i).1
  let η:=fun j:Fin(n+s)=>energy(x.2 j).1
  have e:(∑ f∈chosen m(m+r),∑ g∈chosen n(n+s),selectedWeighted β A f g x)=
      (Real.exp(-2*β*(total ω+total η))*
       FreeMixedEnergyChoicesLite.selectedSum(m:=m)ω β*
       FreeMixedEnergyChoicesLite.selectedSum(m:=n)η β)*‖A x‖^2:=by
    simp only[selectedWeighted,selectedWeight,particleEnergy,ω,η,total,
      FreeMixedEnergyChoicesLite.selectedSum]
    simp_rw[Real.exp_add,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    rw[show β*((∑i,energy(x.1(f i)).1)+∑j,energy(x.2(g j)).1)=
      β*(∑i,energy(x.1(f i)).1)+β*(∑j,energy(x.2(g j)).1) by ring,Real.exp_add]
    ring
  rw[e]
  exact mul_le_mul_of_nonneg_right
    (FreeMixedEnergyChoicesLite.mixed_heat_bound ω η
      (fun _=>Real.sqrt_nonneg _)(fun _=>Real.sqrt_nonneg _) β hβ)(sq_nonneg _)

theorem canonicalRemoval_average{m n r s:ℕ}(β:ℝ)
    (A:Sector(m+r)(n+s)→ℂ)(hA:sectorNormSym A)
    (hInt:∀f∈chosen m(m+r),∀g∈chosen n(n+s),
      Integrable(selectedWeighted β A f g)(sectorMeasure(m+r)(n+s))):
    sectorWeight r s*(∫ x,canonicalRemoval β A x ∂sectorMeasure(m+r)(n+s))=
      sectorWeight(m+r)(n+s)*
        ∫ x,∑ f∈chosen m(m+r),∑ g∈chosen n(n+s),selectedWeighted β A f g x
          ∂sectorMeasure(m+r)(n+s):=by
  rw[integral_finsetSum _ (fun f hf=>integrable_finsetSum _ (hInt f hf))]
  simp_rw[integral_finsetSum _ (fun g hg=>hInt _ _ g hg)]
  have every:∀f∈chosen m(m+r),∀g∈chosen n(n+s),
      (∫ x,selectedWeighted β A f g x ∂sectorMeasure(m+r)(n+s))=
        ∫ x,canonicalRemoval β A x ∂sectorMeasure(m+r)(n+s):=
    fun f hf g hg=>selectedIntegral_eq β A hA f g hf hg
  rw[Finset.sum_congr rfl (fun f hf=>Finset.sum_congr rfl(fun g hg=>every f hf g hg))]
  simp only[Finset.sum_const,nsmul_eq_mul]
  unfold sectorWeight
  have hm:((m+r).factorial:ℝ)=(r.factorial:ℝ)*(chosen m(m+r)).card:=by
    exact_mod_cast(chosen_factorial m r).symm
  have hn:((n+s).factorial:ℝ)=(s.factorial:ℝ)*(chosen n(n+s)).card:=by
    exact_mod_cast(chosen_factorial n s).symm
  field_simp
  rw[hm,hn]
  ring

def sectorNormSq(s t:ℕ)(A:Sector s t→ℂ):ℝ:=
  sectorWeight s t*(∫ p,‖A p‖^2 ∂sectorMeasure s t)

/-- The exact continuous mixed annihilator heat bound. The pointwise
Cauchy/measure conditions follow for actual finite amplitudes, and
explicitly named here until the full native profile registration is
available. All combinatorics and weights are literal. -/
theorem annihilate_sector_bound{m n r s:ℕ}(β:ℝ)(hβ:0<β)
    (u:Sector m n→ℂ)(A:Sector(m+r)(n+s)→ℂ)(hA:sectorNormSym A)
    (hP:∀ᵐ p∂sectorMeasure r s,‖annihilateHeat β u A p‖^2≤
      removalMoment β u*(∫ q,weightedRemaining β A q p∂sectorMeasure m n))
    (hU:0≤removalMoment β u)
    (hAm:Integrable(fun p=>‖annihilateHeat β u A p‖^2)(sectorMeasure r s))
    (hAn:Integrable(fun x=>‖A x‖^2)(sectorMeasure(m+r)(n+s)))
    (hInt:∀f∈chosen m(m+r),∀g∈chosen n(n+s),
      Integrable(selectedWeighted β A f g)(sectorMeasure(m+r)(n+s)))
    (hW:Integrable(fun z:Sector r s×Sector m n=>weightedRemaining β A z.2 z.1)
      ((sectorMeasure r s).prod(sectorMeasure m n))):
    sectorNormSq r s(annihilateHeat β u A)≤
      removalMoment β u*(((m.factorial:ℝ)*(n.factorial:ℝ))/β^(m+n))*
        sectorNormSq(m+r)(n+s)A:=by
  unfold sectorNormSq
  have e:Integrable (fun p=>removalMoment β u*
      (∫ q,weightedRemaining β A q p ∂sectorMeasure m n))(sectorMeasure r s):=
    (hW.integral_prod_left).const_mul _
  have h:=integral_mono_ae hAm e hP
  rw[integral_const_mul,←integral_prod _ hW] at h
  rw[←(measurePreserving_swap (μ:=sectorMeasure m n)(ν:=sectorMeasure r s)).integral_comp'
    (f:=MeasurableEquiv.prodComm)] at h
  simp only[MeasurableEquiv.prodComm_apply,Prod.swap_prod_mk] at h
  simp_rw[weightedRemaining_join] at h
  have hjoin:∫ z:Sector m n×Sector r s,canonicalRemoval β A (joinSector z.1 z.2)
      ∂((sectorMeasure m n).prod(sectorMeasure r s))=
        ∫ x,canonicalRemoval β A x ∂sectorMeasure(m+r)(n+s):=
    (sectorJoinMeasure m n r s).integral_comp' _
  rw[hjoin] at h
  apply (mul_le_mul_of_nonneg_left h (sectorWeight_nonneg _ _)).trans
  rw[←mul_assoc,mul_comm(sectorWeight r s)(removalMoment β u),mul_assoc,
    canonicalRemoval_average β A hA hInt]
  have hi:=integrable_finsetSum _ fun f hf=>integrable_finsetSum _ (hInt f hf)
  have hm:=hAn.const_mul (((m.factorial:ℝ)*(n.factorial:ℝ))/β^(m+n))
  have hb:=integral_mono_ae hi hm(Filter.Eventually.of_forall(sumSelected_bound β hβ A))
  rw[integral_const_mul] at hb
  calc
    _≤removalMoment β u*(sectorWeight(m+r)(n+s)*
      ((((m.factorial:ℝ)*(n.factorial:ℝ))/β^(m+n))*
        ∫ x,‖A x‖^2 ∂sectorMeasure(m+r)(n+s))):=by
       gcongr
    _=_:=by ring

#print axioms LinearJets.RadialGaussian.canonicalRemoval_average
#print axioms LinearJets.RadialGaussian.annihilate_sector_bound
end LinearJets.RadialGaussian
