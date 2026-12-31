import FreeOrdinaryTranslationIdeal
import RadialCayleyGauge
import RadialOnlyEvaluation
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Actual finite-color covariance of ordinary Smooth fields under a
smooth SO(3) frame. The curvature relation is obtained from the
commutator of covariant derivatives, avoiding gauge-specific
nonlinear jet reconstruction. This is a classical gauge identity,
not gauge fixing of the quantum theory. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix LatticeGap
namespace LinearJets.RadialGaussian

abbrev CMat:=Matrix(Fin 3)(Fin 3)ℂ
def colorSkewC(v:Fin 3→ℂ):CMat:=!![0,-v 2,v 1;v 2,0,-v 0;-v 1,v 0,0]
def colorReadC(M:CMat):Fin 3→ℂ:=![M 2 1,M 0 2,M 1 0]

theorem colorSkew_cross(v w:Fin 3→ℂ):
    colorSkewC v*ᵥw=cross v w:=by
  ext i;fin_cases i<;>simp[colorSkewC,cross,Matrix.mulVec,Matrix.dotProduct,Fin.sum_univ_three]<;>ring

theorem cross_adjugate(g:CMat)(v w:Fin 3→ℂ):
    cross(g*ᵥv)(g*ᵥw)=(g.adjugate)ᵀ*ᵥcross v w:=by
  ext i;fin_cases i<;>
    simp[cross,Matrix.mulVec,Matrix.dotProduct,Matrix.adjugate_fin_three,Fin.sum_univ_three,
      Matrix.transpose_apply] <;> ring

theorem ortho_adj(g:CMat)(h:gᵀ*g=1)(d:g.det=1):g.adjugate=gᵀ:=by
  have key:=g.mul_adjugate
  rw[d,one_smul] at key
  calc
    _=(gᵀ*g)*g.adjugate:=by rw[h,one_mul]
    _=gᵀ*(g*g.adjugate):=by rw[mul_assoc]
    _=_:=by rw[key,mul_one]

theorem cross_rot(g:CMat)(h:gᵀ*g=1)(d:g.det=1)(v w:Fin 3→ℂ):
    cross(g*ᵥv)(g*ᵥw)=g*ᵥcross v w:=by
  rw[cross_adjugate,ortho_adj g h d,transpose_transpose]

theorem cross_faithful(v w:Fin 3→ℂ)
    (h:∀a,cross v a=cross w a):v=w:=by
  ext i
  fin_cases i
  · have h:=congrFun(h (![0,1,0]:Fin 3→ℂ))2
    simpa[cross] using h
  · have h:=congrFun(h (![0,0,1]:Fin 3→ℂ))0
    simpa[cross] using h
  · have h:=congrFun(h (![1,0,0]:Fin 3→ℂ))1
    simpa[cross] using h

theorem cross_jacobi(v w z:Fin 3→ℂ):
    cross v(cross w z)-cross w(cross v z)=cross(cross v w)z:=by
  ext i;fin_cases i<;>simp[cross]<;>ring

theorem partialD_cross(μ:Fin 4){v w:VectorField}
    (hv:ContDiff ℝ ∞ v)(hw:ContDiff ℝ ∞ w):
    partialD μ(fun x=>cross(v x)(w x))=
      fun x=>cross(partialD μ v x)(w x)+cross(v x)(partialD μ w x):=by
  funext x i
  fin_cases i<;>simp[cross,partialD_component,partialD_mul_scalar,
    partialD,fderiv_sub,ContinuousLinearMap.sub_apply,
    (hv.differentiable(by simp)).differentiableAt,(hw.differentiable(by simp)).differentiableAt]<;>ring

theorem physical_cov_comm(Φ:Smooth)(μ ν:Fin 4){v:VectorField}
    (hv:ContDiff ℝ ∞ v):
    Φ.cov μ(Φ.cov ν v)-Φ.cov ν(Φ.cov μ v)=fun x=>cross(Φ.curvature μ ν x)(v x):=by
  funext x
  simp only[Smooth.cov,Smooth.curvature]
  simp_rw[partialD,fderiv_add,ContinuousLinearMap.add_apply,←partialD,partialD_cross,
    partialD_comm_global hv μ ν]
  have e:=cross_jacobi(Φ.pot μ x)(Φ.pot ν x)(v x)
  ext i
  fin_cases i<;>simp[cross] at e ⊢<;>ring

def gaugeVec(g:R4→RealColorMatrix)(v:VectorField):VectorField:=
  fun x=>(g x).map(fun r:ℝ=>(r:ℂ))*ᵥv x

theorem partialD_gaugeVec(μ:Fin 4){g:R4→RealColorMatrix}
    (hg:ContDiff ℝ ∞ g){v:VectorField}(hv:ContDiff ℝ ∞ v):
    partialD μ(gaugeVec g v)=fun x=>
      (partialD μ g x).map(fun r:ℝ=>(r:ℂ))*ᵥv x+
      (g x).map(fun r:ℝ=>(r:ℂ))*ᵥpartialD μ v x:=by
  funext x i
  simp[gaugeVec,Matrix.mulVec,Matrix.dotProduct,partialD,
    fderiv_sum,fderiv_mul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    Complex.ofRealCLM.fderiv_comp,ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j _;ring

theorem gaugeConnection_skew(g:R4→RealColorMatrix)(hg:ContDiff ℝ ∞ g)
    (ho:∀x,g x*(g x)ᵀ=1)(Φ:Smooth)(μ:Fin 4)(x:R4):
    (gaugeConnection g Φ μ x)ᵀ= -gaugeConnection g Φ μ x:=by
  have e:=congrFun(congrArg(partialD μ)(funext ho))x
  have p:partialD μ g x*(g x)ᵀ+g x*(partialD μ g x)ᵀ=0:=by
    ext i j
    simp[partialD,fderiv_mul,Matrix.mul_apply,Matrix.transpose_apply,
      ContinuousLinearMap.add_apply] at e ⊢
    exact congrFun(congrFun e i)j
  unfold gaugeConnection
  simp only[transpose_sub,transpose_mul,colorSkew_transpose,transpose_transpose,mul_neg,neg_mul]
  rw[eq_neg_of_add_eq_zero_right p]
  noncomm_ring

theorem gauge_covariance(Φ:Smooth)(g:R4→RealColorMatrix)(hg:ContDiff ℝ ∞ g)
    (ho:∀x,g x*(g x)ᵀ=1)(ho':∀x,(g x)ᵀ*g x=1)
    (μ:Fin 4)(v:VectorField)(hv:ContDiff ℝ ∞ v):
    (gaugeColor g Φ hg).cov μ(gaugeVec g v)=gaugeVec g(Φ.cov μ v):=by
  funext x
  let G:= (g x).map(fun r:ℝ=>(r:ℂ))
  let dG:= (partialD μ g x).map(fun r:ℝ=>(r:ℂ))
  have inverse:Gᵀ*G=1:=by
    simpa[G,←Matrix.map_mul] using congrArg(Matrix.map · Complex.ofReal)(ho' x)
  have sk:colorSkewC((gaugeColor g Φ hg).pot μ x)=
      G*colorSkewC(Φ.pot μ x)*Gᵀ-dG*Gᵀ:=by
    have h:=congrArg(Matrix.map · Complex.ofReal)
      (colorSkew_read(gaugeConnection_skew g hg ho Φ μ x))
    simpa[gaugeColor,gaugeConnection,Smooth.pot,colorSkew,colorSkewC,Matrix.map_mul,
      Matrix.map_sub,Matrix.map_transpose,G,dG] using h
  unfold Smooth.cov
  rw[partialD_gaugeVec μ hg hv,←colorSkew_cross,sk]
  simp only[gaugeVec,←G,←dG,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.mulVec_mulVec]
  rw[←Matrix.mulVec_mulVec Gᵀ G,inverse,Matrix.one_mulVec]
  simp[Matrix.add_mulVec,colorSkew_cross]
  abel

theorem gauge_curvature(Φ:Smooth)(g:R4→RealColorMatrix)(hg:ContDiff ℝ ∞ g)
    (ho:∀x,g x*(g x)ᵀ=1)(ho':∀x,(g x)ᵀ*g x=1)(hd:∀x,(g x).det=1)
    (μ ν:Fin 4):
    (gaugeColor g Φ hg).curvature μ ν=gaugeVec g(Φ.curvature μ ν):=by
  funext x
  apply cross_faithful
  intro w
  let G:CMat:=(g x).map(fun r:ℝ=>(r:ℂ))
  let v:VectorField:=fun _=>Gᵀ*ᵥw
  have gv:gaugeVec g v x=w:=by
    simp[gaugeVec,v,G,Matrix.mulVec_mulVec,←Matrix.map_mul,ho]
  have hV:ContDiff ℝ ∞ v:=contDiff_const
  have hv:ContDiff ℝ ∞(gaugeVec g v):=by unfold gaugeVec;fun_prop
  have e:=congrFun(physical_cov_comm(gaugeColor g Φ hg) μ ν hv)x
  have f:=congrFun(physical_cov_comm Φ μ ν hV)x
  simp_rw[gauge_covariance Φ g hg ho ho' _ _ hV] at e
  simp only[Pi.sub_apply,gaugeVec] at e f
  rw[←Matrix.mulVec_sub,f] at e
  have H:Gᵀ*G=1:=by simpa[G,←Matrix.map_mul] using congrArg(Matrix.map · Complex.ofReal)(ho' x)
  have D:G.det=1:=by simp[G,Matrix.det_map,hd x]
  rw[←cross_rot G H D] at e
  simpa[gaugeVec,G,gv] using e.symm

/-- Actual covariant jet strings are transported without changing
their value at the origin when g(0)=1. -/
theorem gauge_covs(Φ:Smooth)(g:R4→RealColorMatrix)(hg:ContDiff ℝ ∞ g)
    (ho:∀x,g x*(g x)ᵀ=1)(ho':∀x,(g x)ᵀ*g x=1)
    (ds:List(Fin 4))(v:VectorField)(hv:ContDiff ℝ ∞ v):
    (gaugeColor g Φ hg).covs ds(gaugeVec g v)=gaugeVec g(Φ.covs ds v):=by
  induction ds with
  | nil=>rfl
  | cons μ ds ih=>
    simp only[Smooth.covs,List.foldr_cons]
    rw[ih,gauge_covariance Φ g hg ho ho' μ _ (covs_smooth Φ ds hv)]

theorem gauge_value_invariant(Φ:Smooth)(g:R4→RealColorMatrix)(hg:ContDiff ℝ ∞ g)
    (ho:∀x,g x*(g x)ᵀ=1)(ho':∀x,(g x)ᵀ*g x=1)(hd:∀x,(g x).det=1)
    (h0:g 0=1)(P:Raw):
    (gaugeColor g Φ hg).value P=Φ.value P:=by
  have eq:(gaugeColor g Φ hg).value=Φ.value:=by
    apply FreeAlgebra.hom_ext
    funext p
    rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
    · simp[Smooth.value,Smooth.factor,gauge_curvature Φ g hg ho ho' hd,
        gauge_covs Φ g hg ho ho' _ _ (curvature_smooth_global Φ _ _),gaugeVec,h0]
    · simp[Smooth.value,Smooth.factor,gaugeColor,←gaugeVec,
        gauge_covs Φ g hg ho ho' _ _ (Φ.ψ_smooth _ _),gaugeVec,h0]
  exact DFunLike.congr_fun eq P

#print axioms LinearJets.RadialGaussian.gauge_covariance
#print axioms LinearJets.RadialGaussian.gauge_value_invariant
end LinearJets.RadialGaussian
