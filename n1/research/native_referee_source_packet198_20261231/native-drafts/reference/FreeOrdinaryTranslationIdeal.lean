import FreeWeylTensorSymmetry
import FreeRawPerturbation

/-! Actual ordinary classical ideal stable under translations and the
raw derivative. Evaluate each Grassmann word against a scalar dual,
expand odd coefficient vectors in their fixed finite coordinate
generators, and compare finite first jets. No topology on Raw or the
exterior algebra, and no free equation/radial assumption. -/
noncomputable section
open scoped BigOperators
open LatticeGap
open LinearJets.RadialRaw
namespace LinearJets.RadialGaussian

def translateSmooth(Φ:Smooth)(y:R4):Smooth where
  A μ x:=Φ.A μ(x+y)
  A_smooth μ:=(Φ.A_smooth μ).comp (contDiff_id.add contDiff_const)
  size:=Φ.size
  ψ j α x:=Φ.ψ j α(x+y)
  ψ_smooth j α:=(Φ.ψ_smooth j α).comp(contDiff_id.add contDiff_const)

theorem partialD_translate {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {f:R4→E}(hf:ContDiff ℝ ∞ f)(y:R4)(μ:Fin 4):
    partialD μ(fun x=>f(x+y))=fun x=>partialD μ f(x+y):=by
  funext x
  unfold partialD
  have h:=((hf.differentiable(by simp)).differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const y)).fderiv
  rw[h]
  simp

theorem flat_translate(ds:List(Fin 4)){f:VectorField}(hf:ContDiff ℝ ∞ f)(y:R4):
    flat ds(fun x=>f(x+y))=fun x=>flat ds f(x+y):=by
  induction ds with
  | nil=>rfl
  | cons μ ds ih=>simp only[flat];rw[ih,partialD_translate(flat_smooth ds hf)]

theorem curl_translate(Φ:Smooth)(y:R4)(ρ σ:Fin 4):
    curl(translateSmooth Φ y)ρ σ=fun x=>curl Φ ρ σ(x+y):=by
  unfold curl
  rw[show (translateSmooth Φ y).pot σ=(fun x=>Φ.pot σ(x+y)) from rfl,
    show (translateSmooth Φ y).pot ρ=(fun x=>Φ.pot ρ(x+y)) from rfl,
    partialD_translate(pot_smooth Φ σ),partialD_translate(pot_smooth Φ ρ)]

def ordinaryCoord(Φ:Smooth)(p:Factor)(y:R4):Option(Fin Φ.size)→ℂ:=
  match p with
  | (.curv ds ρ σ,c)=>fun i=>if i=none then flat ds(curl Φ ρ σ)y c else 0
  | (.gluino ds α,c)=>fun i=>i.elim 0 (fun j=>flat ds(Φ.ψ j α)y c)

def ordinaryGen(Φ:Smooth):Option(Fin Φ.size)→Smooth.Grassmann Φ.size:=
  fun i=>i.elim 1 (fun j=>ExteriorAlgebra.ι ℂ(Pi.single j 1))

theorem leading_coord(Φ:Smooth)(p:Factor)(y:R4):
    leading(translateSmooth Φ y)p=
      ∑ i:Option(Fin Φ.size),ordinaryCoord Φ p y i•ordinaryGen Φ i:=by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · simp[leading,ordinaryCoord,ordinaryGen,curl_translate,flat_translate,
      curl_smooth_native,Algebra.algebraMap_eq_smul_one,Fintype.sum_option]
  · simp only[leading,ordinaryCoord,ordinaryGen,Fintype.sum_option,Option.elim,
      zero_smul,zero_add]
    rw[←map_sum]
    congr 1
    simp[translateSmooth,flat_translate,Finset.univ_sum_single]

theorem ordinaryCoord_jet(Φ:Smooth)(p:Factor)(i:Option(Fin Φ.size))(μ:Fin 4):
    SameFirstJet
      (fun t=>ordinaryCoord Φ p (t•Pi.single μ 1)i)
      (fun t=>ordinaryCoord Φ p 0 i+(t:ℂ)*ordinaryCoord Φ(derivativeFactor μ p)0 i):=by
  have d (f:VectorField)(h:ContDiff ℝ ∞ f)(c:Fin 3):
      HasDerivAt(fun t:ℝ=>f(t•Pi.single μ 1)c)(partialD μ f 0 c)0:=by
    have hc:HasFDerivAt(fun x:R4=>f x c)
        ((ContinuousLinearMap.proj c).comp(fderiv ℝ f 0))0 :=
      (ContinuousLinearMap.proj c).hasFDerivAt.comp 0
        ((h.differentiable(by simp)).differentiableAt.hasFDerivAt)
    simpa[partialD,ContinuousLinearMap.comp_apply] using
      hc.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0:ℝ)).smul_const(Pi.single μ (1:ℝ))) (by simp)
  have lin (a b:ℂ):HasDerivAt(fun t:ℝ=>a+(t:ℂ)*b)b 0:=by
    simpa using ((Complex.hasDerivAt_ofReal 0).mul_const b).const_add a
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩ <;> cases i
  · simp only[ordinaryCoord,derivativeFactor,if_true,flat]
    exact ⟨by simp,_,d _ (flat_smooth _ (curl_smooth_native Φ _ _)) _,lin _ _⟩
  · simp[ordinaryCoord,derivativeFactor,SameFirstJet,hasDerivAt_const]
  · simp[ordinaryCoord,derivativeFactor,SameFirstJet,hasDerivAt_const]
  · exact ⟨by simp[ordinaryCoord],_,d _ (flat_smooth _ (Φ.ψ_smooth _ _)) _,lin _ _⟩

/-- Scalar evaluation of a word with arbitrary coordinate maps. -/
def scalarWordCoords(Φ:Smooth)(L:Smooth.Grassmann Φ.size→ₗ[ℂ]ℂ)
    (q:Factor→Option(Fin Φ.size)→ℂ)(w:List Factor):ℂ:=
  ∑ i:Fin w.length→Option(Fin Φ.size),
    (∏ j:Fin w.length,q(w.get j)(i j))*
      L((List.ofFn fun j:Fin w.length=>ordinaryGen Φ(i j)).prod)

theorem scalarWordCoords_expand(Φ:Smooth)(L:Smooth.Grassmann Φ.size→ₗ[ℂ]ℂ)
    (q:Factor→Option(Fin Φ.size)→ℂ)(w:List Factor):
    L((w.map fun p=>∑ i,q p i•ordinaryGen Φ i).prod)=scalarWordCoords Φ L q w:=by
  induction w generalizing L with
  | nil=>simp[scalarWordCoords]
  | cons a l ih=>
    simp only[List.map_cons,List.prod_cons,Finset.sum_mul,map_sum,smul_mul_assoc,map_smul]
    let e:(Fin(l.length+1)→Option(Fin Φ.size))≃
        (Option(Fin Φ.size)×(Fin l.length→Option(Fin Φ.size))):=
      Equiv.piFinSucc(fun _=>Option(Fin Φ.size))
    unfold scalarWordCoords
    rw[show (a::l).length=l.length+1 from rfl]
    rw[Fintype.sum_equiv e _ _ (fun z=>by simp[e,Fin.prod_univ_succ,List.ofFn_succ])]
    rw[Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    let L':Smooth.Grassmann Φ.size→ₗ[ℂ]ℂ:=L.comp(LinearMap.mulLeft ℂ(ordinaryGen Φ i))
    simp only[←show L'( (l.map fun p=>∑ i,q p i•ordinaryGen Φ i).prod)=_ from rfl]
    rw[ih L']
    simp[scalarWordCoords,L',Finset.mul_sum,mul_assoc]

theorem scalarWordCoords_jet(Φ:Smooth)(L:Smooth.Grassmann Φ.size→ₗ[ℂ]ℂ)
    (w:List Factor)(μ:Fin 4):
    SameFirstJet
      (fun t=>scalarWordCoords Φ L(fun p i=>ordinaryCoord Φ p(t•Pi.single μ 1)i)w)
      (fun t=>scalarWordCoords Φ L(fun p i=>ordinaryCoord Φ p 0 i+
         (t:ℂ)*ordinaryCoord Φ(derivativeFactor μ p)0 i)w):=by
  unfold scalarWordCoords
  apply SameFirstJet.sum
  intro u _
  apply SameFirstJet.mul
  · -- finite product of actual scalar coordinate first jets
    induction (Finset.univ:Finset(Fin w.length)) using Finset.induction_on with
    | empty=>exact SameFirstJet.const 1
    | insert j s hj ih=>simp only[Finset.prod_insert hj]
      exact (ordinaryCoord_jet Φ(w.get j)(u j)μ).mul ih
  · exact SameFirstJet.const _

/-- Evaluate the literal ordinary Raw polynomial along a translated
field. Comparing finite word scalar expansions with the affine raw
perturbation proves the exact derivative for every scalar dual. -/
theorem translated_value_jet(Φ:Smooth)(P:Raw)(μ:Fin 4)
    (L:Smooth.Grassmann Φ.size→ₗ[ℂ]ℂ):
    HasDerivAt (fun t:ℝ=>L(linValue(translateSmooth Φ(t•Pi.single μ 1))P))
      (L(linValue Φ(derivativeRaw μ P)))0:=by
  have h:SameFirstJet
      (fun t:ℝ=>L(linValue(translateSmooth Φ(t•Pi.single μ 1))P))
      (fun t:ℝ=>L(linValue Φ(rawPerturb μ t P))) := by
    induction mem_word P using Submodule.span_induction with
    | zero=>simp;exact SameFirstJet.const 0
    | add P Q _ _ hP hQ=>simp only[map_add];exact hP.add hQ
    | smul c P _ hP=>simp only[map_smul,smul_eq_mul];exact (SameFirstJet.const c).mul hP
    | mem P hP=>
      obtain⟨w,rfl⟩:=hP
      simp only[word,map_list_prod,List.map_map]
      simp_rw[linValue,FreeAlgebra.lift_ι_apply,leading_coord]
      rw[show (fun t:ℝ=>L((w.map fun p=>leading Φ p+(t:ℂ)•leading Φ(derivativeFactor μ p)).prod))=
          fun t=>scalarWordCoords Φ L(fun p i=>ordinaryCoord Φ p 0 i+
          (t:ℂ)*ordinaryCoord Φ(derivativeFactor μ p)0 i)w by
        funext t
        rw[←scalarWordCoords_expand]
        congr 1
        congr 1
        apply List.map_congr_left
        intro p _
        simp[leading_coord Φ p 0,leading_coord Φ (derivativeFactor μ p) 0,Finset.smul_sum,
          Finset.sum_add_distrib,add_smul,smul_smul]]
      simp_rw[scalarWordCoords_expand]
      exact scalarWordCoords_jet Φ L w μ
  obtain⟨_,d,left,right⟩:=h
  have actual:=rawPerturb_scalar_derivative μ P (L.comp(linValue Φ).toLinearMap)
  have q:=right.unique actual
  simpa only[q] using left

theorem actual_translated_ordinary_ideal(μ:Fin 4)(P:Raw)(hP:P∈ordinaryZero):
    derivativeRaw μ P∈ordinaryZero:=by
  rw[ordinaryZero,Submodule.mem_iInf] at hP ⊢
  intro Φ
  change linValue Φ(derivativeRaw μ P)=0
  apply Subspace.forall_dual_apply_eq_zero_iff.mp
  intro L
  have h:=translated_value_jet Φ P μ L
  have ez:(fun t:ℝ=>L(linValue(translateSmooth Φ(t•Pi.single μ 1))P))=0:=by
    funext t
    rw[hP(translateSmooth Φ(t•Pi.single μ 1)),map_zero]
    rfl
  rw[ez] at h
  exact h.unique(hasDerivAt_const _ _)

#print axioms LinearJets.RadialGaussian.actual_translated_ordinary_ideal
end LinearJets.RadialGaussian
