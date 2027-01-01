import FreeSmoothWeylRows
import RadialPotentialActual

/-! Literal Smooth.Free PDE in the inverse WvSymbol coordinates.
No interacting equation imposed on full covariant curvature; this is
the FREE ORDINARY curvature dA and ordinary derivatives of ψ. -/
noncomputable section
open scoped BigOperators Matrix
open LatticeGap LatticeDag LatticeDag.RingSplit.FreeModel
open XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets.RadialGaussian

theorem partialD_smooth_global {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {f:R4→E}(hf:ContDiff ℝ ∞ f)(μ:Fin 4):ContDiff ℝ ∞ (partialD μ f):=by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem diffWeyl_smooth (a b:Fin 2){f:VectorField}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (diffWeyl a b f):=by
  exact contDiff_sum fun μ _=>contDiff_const.smul(partialD_smooth_global hf μ)

theorem flatWeyl_smooth(ds:List(Fin 2×Fin 2)){f:VectorField}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (flatWeyl ds f):=by
  induction ds with
  | nil=>exact hf
  | cons p ds ih=>exact diffWeyl_smooth _ _ ih

theorem diffWeyl_add(a b:Fin 2){f g:VectorField}(hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g):diffWeyl a b(f+g)=diffWeyl a b f+diffWeyl a b g:=by
  funext x
  simp[diffWeyl,partialD,fderiv_add,(hf.differentiable(by simp)).differentiableAt,
    (hg.differentiable(by simp)).differentiableAt,smul_add,Finset.sum_add_distrib]

theorem diffWeyl_smul(a b:Fin 2)(z:ℂ){f:VectorField}(hf:ContDiff ℝ ∞ f):
    diffWeyl a b(z•f)=z•diffWeyl a b f:=by
  funext x
  simp[diffWeyl,partialD,fderiv_const_smul,(hf.differentiable(by simp)).differentiableAt,
    Finset.smul_sum,smul_smul,mul_comm]

theorem diffWeyl_comm(a b c d:Fin 2){f:VectorField}(hf:ContDiff ℝ ∞ f):
    diffWeyl a b(diffWeyl c d f)=diffWeyl c d(diffWeyl a b f):=by
  funext x
  simp only[diffWeyl]
  simp_rw[partialD,fderiv_sum,fderiv_const_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,Finset.smul_sum,smul_smul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  simp only[←partialD,partialD_comm_global hf μ ν,mul_comm]

theorem flatWeyl_permutation(ds es:List(Fin 2×Fin 2)){f:VectorField}
    (hf:ContDiff ℝ ∞ f)(h:ds.Perm es):
    flatWeyl ds f=flatWeyl es f:=by
  induction h with
  | nil=>rfl
  | cons p h ih=>simp[flatWeyl,ih]
  | swap p q l=>exact diffWeyl_comm _ _ _ _ (flatWeyl_smooth _ hf)
  | trans _ _ h1 h2=>exact h1.trans h2

theorem curl_smooth_native(Φ:Smooth)(ρ σ:Fin 4):ContDiff ℝ ∞(curl Φ ρ σ):=
  (partialD_smooth_global(pot_smooth Φ σ)ρ).sub
    (partialD_smooth_global(pot_smooth Φ ρ)σ)

theorem curl_bianchi_native(Φ:Smooth)(a b c:Fin 4):
    partialD a(curl Φ b c)+partialD b(curl Φ c a)+partialD c(curl Φ a b)=0:=by
  funext x
  simp only[curl]
  simp_rw[partialD,fderiv_sub,ContinuousLinearMap.sub_apply]
  simp only[←partialD]
  rw[partialD_comm_global(pot_smooth Φ c)a b,
    partialD_comm_global(pot_smooth Φ a)b c,
    partialD_comm_global(pot_smooth Φ b)c a]
  abel

def realColourToComplex: (Fin 3→ℝ)→L[ℝ](Fin 3→ℂ):=
  ContinuousLinearMap.pi fun a=>Complex.ofRealCLM.comp(ContinuousLinearMap.proj a)

theorem pot_partial(Φ:Smooth)(ρ μ:Fin 4)(x:R4):
    partialD ρ(Φ.pot μ)x=realColourToComplex(partialD ρ(Φ.A μ)x):=by
  unfold partialD
  change fderiv ℝ (realColourToComplex∘Φ.A μ)x _=_
  rw[realColourToComplex.fderiv_comp _ ((Φ.A_smooth μ).differentiable(by simp)).differentiableAt]
  rfl

theorem curl_maxwell_native(Φ:Smooth)(hΦ:Φ.Free)(ν:Fin 4):
    ∑ μ:Fin 4,partialD μ(curl Φ μ ν)=0:=by
  funext x
  have h:=congrArg realColourToComplex (hΦ.maxwell ν x)
  simp_rw[map_sum,map_sub] at h
  simp only[Finset.sum_apply,Pi.zero_apply]
  -- the degree-one complexification commutes with every real derivative
  -- on the actual original real color potential.
  simpa[curl,pot_partial,partialD,fderiv_sub,ContinuousLinearMap.sub_apply,
    realColourToComplex,ContinuousLinearMap.comp_apply] using h

theorem spin_left_weyl(Φ:Smooth)(hΦ:Φ.Free)(j:Fin Φ.size)(b:Fin 2):
    diffWeyl 0 b(spinLeft Φ j 1)-diffWeyl 1 b(spinLeft Φ j 0)=0:=by
  funext x
  have h:=hΦ.dirac j ⟨b.val+2,by omega⟩ x
  fin_cases b <;>
    simp[diffWeyl,Drow,spinLeft,gammaSpin,Fin.sum_univ_four,smul_smul] at h ⊢ <;>
      linear_combination ((1/2:ℂ)•h)

theorem spin_right_weyl(Φ:Smooth)(hΦ:Φ.Free)(j:Fin Φ.size)(a:Fin 2):
    diffWeyl a 0(spinRight Φ j 1)-diffWeyl a 1(spinRight Φ j 0)=0:=by
  funext x
  have h:=hΦ.dirac j ⟨a.val,by omega⟩ x
  fin_cases a <;>
    simp[diffWeyl,Drow,spinRight,gammaSpin,Fin.sum_univ_four,smul_smul] at h ⊢ <;>
      linear_combination ((-1/2:ℂ)•h)

theorem curvLeft_symmetric(Φ:Smooth)(a b:Fin 2):curvLeft Φ a b=curvLeft Φ b a:=by
  fin_cases a <;> fin_cases b <;> rfl

theorem curvRight_symmetric(Φ:Smooth)(a b:Fin 2):curvRight Φ a b=curvRight Φ b a:=by
  fin_cases a <;> fin_cases b <;> rfl

/-- The actual eight Maxwell/Bianchi row functions in the source basis. -/
def maxBiaRows(Φ:Smooth)(j:Fin 8):VectorField:=
  ![∑ i:Fin 4,partialD i(curl Φ i 0),
    ∑ i:Fin 4,partialD i(curl Φ i 1),
    ∑ i:Fin 4,partialD i(curl Φ i 2),
    ∑ i:Fin 4,partialD i(curl Φ i 3),
    partialD 0(curl Φ 1 2)+partialD 1(curl Φ 2 0)+partialD 2(curl Φ 0 1),
    partialD 0(curl Φ 1 3)+partialD 1(curl Φ 3 0)+partialD 3(curl Φ 0 1),
    partialD 0(curl Φ 2 3)+partialD 2(curl Φ 3 0)+partialD 3(curl Φ 0 2),
    partialD 1(curl Φ 2 3)+partialD 2(curl Φ 3 1)+partialD 3(curl Φ 1 2)]j

theorem maxBiaRows_zero(Φ:Smooth)(hΦ:Φ.Free)(j:Fin 8):maxBiaRows Φ j=0:=by
  fin_cases j <;> simp[maxBiaRows,curl_maxwell_native Φ hΦ,curl_bianchi_native]

def curvWeylRows(Φ:Smooth)(j:Fin 8):VectorField:=
  ![diffWeyl 0 0(curvLeft Φ 1 0)-diffWeyl 1 0(curvLeft Φ 0 0),
    diffWeyl 0 0(curvLeft Φ 1 1)-diffWeyl 1 0(curvLeft Φ 0 1),
    diffWeyl 0 1(curvLeft Φ 1 0)-diffWeyl 1 1(curvLeft Φ 0 0),
    diffWeyl 0 1(curvLeft Φ 1 1)-diffWeyl 1 1(curvLeft Φ 0 1),
    -(diffWeyl 0 0(curvRight Φ 1 0)-diffWeyl 0 1(curvRight Φ 0 0)),
    -(diffWeyl 0 0(curvRight Φ 1 1)-diffWeyl 0 1(curvRight Φ 0 1)),
    -(diffWeyl 1 0(curvRight Φ 1 0)-diffWeyl 1 1(curvRight Φ 0 0)),
    -(diffWeyl 1 0(curvRight Φ 1 1)-diffWeyl 1 1(curvRight Φ 0 1))]j

def U8C:Matrix(Fin 8)(Fin 8)ℂ:=
  !![-I,-1,0,0,0,0,1,-I;
     0,0,I,1,-1,I,0,0;
     0,0,I,-1,1,I,0,0;
     I,-1,0,0,0,0,1,I;
     I,1,0,0,0,0,1,-I;
     0,0,-I,1,1,I,0,0;
     0,0,-I,-1,-1,I,0,0;
     -I,1,0,0,0,0,1,I]

/-- Exact 1/8 row transform: earlier strict finite certificate says
4·B2=U8·A, B2=2·actual Weyl divergence. -/
theorem actual_Weyl_row_identity(Φ:Smooth)(j:Fin 8):
    (8:ℂ)•curvWeylRows Φ j=∑ i,U8C j i•maxBiaRows Φ i:=by
  funext x
  -- substitute explicit inverse curvature frame and Drow entries, use
  -- antisymmetry of curl, then distributivity of ordinary derivative.
  -- This reproduces the integer coefficientIdentity after complexifying.
  fin_cases j <;>
    simp[curvWeylRows,U8C,maxBiaRows,curvLeft,curvRight,diffWeyl,Drow,
      partialD,fderiv_add,fderiv_sub,fderiv_const_smul,Fin.sum_univ_eight,
      Fin.sum_univ_four,Finset.smul_sum,smul_smul,curl] <;> module

theorem curvWeylRows_zero(Φ:Smooth)(hΦ:Φ.Free)(j:Fin 8):
    curvWeylRows Φ j=0:=by
  have h:=actual_Weyl_row_identity Φ j
  simp[maxBiaRows_zero Φ hΦ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

#print axioms LinearJets.RadialGaussian.curvWeylRows_zero
#print axioms LinearJets.RadialGaussian.spin_left_weyl
#print axioms LinearJets.RadialGaussian.spin_right_weyl
end LinearJets.RadialGaussian
