import ActualOldOrdinaryGramSparseL2Operator432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Original compression contour: center (lo+hi)/2 and radius hi/2,
positive lower lo. Numerical range proof in Euclidean norm followed
by actual nonsingular matrix inverse, no spectral branch choice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 1500000
variable {I:Type*}[Fintype I][DecidableEq I]
def actualOldOrdinaryGramContourPoint432(lo hi t:ℝ):ℂ:=
  ((lo+hi)/2:ℝ)+(hi/2:ℝ)*Complex.exp (2*Real.pi*t*Complex.I)
theorem actualOldOrdinaryGramContourDistance432(lo hi r t:ℝ)(hlo:0<lo)(hl:lo≤r)(hr:r≤hi):
    lo/2≤‖(r:ℂ)-actualOldOrdinaryGramContourPoint432 lo hi t‖:=by
  have hhi:0≤hi:=hlo.le.trans (hl.trans hr)
  let c:ℝ:=(lo+hi)/2
  let e:=Complex.exp (2*Real.pi*t*Complex.I)
  have he:‖e‖=1:=by unfold e;rw [Complex.norm_exp];simp
  have hc:‖(r:ℂ)-(c:ℂ)‖≤(hi-lo)/2:=by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    dsimp [c];constructor <;> linarith
  have h:‖(hi/2:ℝ)•e‖≤‖(r:ℂ)-(c:ℂ)‖+‖(r:ℂ)-actualOldOrdinaryGramContourPoint432 lo hi t‖:=by
    calc
      _=‖((r:ℂ)-(c:ℂ))-((r:ℂ)-actualOldOrdinaryGramContourPoint432 lo hi t)‖:=by
        congr 1
        unfold actualOldOrdinaryGramContourPoint432 c e
        push_cast
        simp [Algebra.smul_def] <;> ring
      _≤_:=norm_sub_le _ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤hi/2),he,mul_one] at h
  linarith

theorem actualOldOrdinaryGramHermitianDotReal432(A:Matrix I I ℂ)(hA:Aᴴ=A)(v:I→ℂ):
    ((dotProduct (star v) (A*ᵥ v)).re:ℂ)=dotProduct (star v) (A*ᵥ v):=by
  let s:=dotProduct (star v) (A*ᵥ v)
  have h:conj s=s:=by
    calc
      _=dotProduct (star (A*ᵥ v)) v:=by
        unfold s dotProduct
        simp only [map_sum,map_mul,Pi.star_apply,Complex.star_def,Complex.conj_conj]
        apply Finset.sum_congr rfl;intro i _;ring
      _=s:=by
        have hh:=actualOldOrdinaryGramL2DotAdjoint432 A v v
        rw [hA] at hh
        exact hh.symm
  have hh:=congrArg Complex.im h
  simp only [Complex.conj_im] at hh
  change (s.re:ℂ)=s
  apply Complex.ext <;> simp [show s.im=0 by linarith]

theorem actualOldOrdinaryGramContourVectorFloor432(A:Matrix I I ℂ)(hA:Aᴴ=A)
    (lo hi t:ℝ)(hlo:0<lo)
    (hL:∀v:I→ℂ,lo*actualOldOrdinaryGramL2Vec432 v^2≤(dotProduct (star v) (A*ᵥ v)).re)
    (hU:‖A‖≤hi)(v:I→ℂ):
    lo/2*actualOldOrdinaryGramL2Vec432 v≤
      actualOldOrdinaryGramL2Vec432 ((A-actualOldOrdinaryGramContourPoint432 lo hi t • 1)*ᵥ v):=by
  let N:=actualOldOrdinaryGramL2Vec432 v
  let z:=actualOldOrdinaryGramContourPoint432 lo hi t
  let w:=(A-z•1)*ᵥ v
  have hn:0≤N:=actualOldOrdinaryGramL2VecNonneg432 _
  by_cases hN:N=0
  · change lo/2*N≤actualOldOrdinaryGramL2Vec432 w
    rw [hN,mul_zero]
    exact actualOldOrdinaryGramL2VecNonneg432 _
  have hNp:0<N:=lt_of_le_of_ne hn (Ne.symm hN)
  let r:ℝ:=(dotProduct (star v) (A*ᵥ v)).re/N^2
  have hrL:lo≤r:=(le_div_iff₀ (by positivity)).2 (hL v)
  have hrU:r≤hi:=by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _≤‖dotProduct (star v) (A*ᵥ v)‖:=Complex.re_le_norm _
      _≤N*actualOldOrdinaryGramL2Vec432 (A*ᵥ v):=actualOldOrdinaryGramL2DotNorm432 _ _
      _≤N*(hi*N):=mul_le_mul_of_nonneg_left
        ((actualOldOrdinaryGramL2MulVec432 _ _).trans (mul_le_mul_of_nonneg_right hU hn)) hn
      _=_:=by ring
  have hD:lo/2≤‖(r:ℂ)-z‖:=actualOldOrdinaryGramContourDistance432 lo hi r t hlo hrL hrU
  have hr:dotProduct (star v) (A*ᵥ v)=(r:ℂ)*(N^2:ℝ):=by
    rw [←actualOldOrdinaryGramHermitianDotReal432 A hA v]
    dsimp [r]
    push_cast
    field_simp [show (N:ℂ)≠0 by exact_mod_cast hN]
  have hdot:dotProduct (star v) w=((r:ℂ)-z)*(N^2:ℝ):=by
    unfold w
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,hr,actualOldOrdinaryGramL2DotSelf432]
    simp [N,smul_eq_mul]
    ring
  have h:=actualOldOrdinaryGramL2DotNorm432 v w
  rw [hdot,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg N)] at h
  have hlow:=mul_le_mul_of_nonneg_right hD (sq_nonneg N)
  change lo/2*N≤actualOldOrdinaryGramL2Vec432 w
  by_contra! hbad
  have hmul:=mul_lt_mul_of_pos_left hbad hNp
  nlinarith [hlow.trans h]

theorem actualOldOrdinaryGramInverseFromFloor432(A:Matrix I I ℂ)(δ:ℝ)(hδ:0<δ)
    (hf:∀v:I→ℂ,δ*actualOldOrdinaryGramL2Vec432 v≤actualOldOrdinaryGramL2Vec432 (A*ᵥ v)):
    IsUnit A ∧ ‖A⁻¹‖≤δ⁻¹:=by
  have hinj:Function.Injective (fun v:I→ℂ=>A*ᵥ v):=by
    intro v w h
    change A*ᵥ v=A*ᵥ w at h
    have h0:=hf (v-w)
    rw [Matrix.mulVec_sub,h,sub_self,actualOldOrdinaryGramL2VecZero432] at h0
    have hv:actualOldOrdinaryGramL2Vec432 (v-w)=0:=by nlinarith [actualOldOrdinaryGramL2VecNonneg432 (v-w)]
    have he:((EuclideanSpace.equiv I ℂ).symm (v-w))=0:=norm_eq_zero.mp hv
    have hzero:v-w=0:=(EuclideanSpace.equiv I ℂ).symm.injective (by simpa using he)
    exact sub_eq_zero.mp hzero
  have hU:IsUnit A:=Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hU,?_⟩
  apply actualOldOrdinaryGramOperatorFromVec432 _ _ (by positivity)
  intro v
  have h:=hf (A⁻¹*ᵥ v)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),Matrix.one_mulVec] at h
  rw [←div_eq_inv_mul]
  exact (le_div_iff₀ hδ).2 (by simpa [mul_comm] using h)

theorem actualOldOrdinaryGramContourPerturbInverse432(A B:Matrix I I ℂ)(hA:Aᴴ=A)
    (lo hi t:ℝ)(hlo:0<lo)
    (hL:∀v:I→ℂ,lo*actualOldOrdinaryGramL2Vec432 v^2≤(dotProduct (star v) (A*ᵥ v)).re)
    (hU:‖A‖≤hi)(hB:‖B-A‖≤lo/4):
    IsUnit (B-actualOldOrdinaryGramContourPoint432 lo hi t•1) ∧
      ‖(B-actualOldOrdinaryGramContourPoint432 lo hi t•1)⁻¹‖≤4/lo:=by
  let z:=actualOldOrdinaryGramContourPoint432 lo hi t
  have hh(v:I→ℂ):lo/4*actualOldOrdinaryGramL2Vec432 v≤actualOldOrdinaryGramL2Vec432 ((B-z•1)*ᵥ v):=by
    have hA0:=actualOldOrdinaryGramContourVectorFloor432 A hA lo hi t hlo hL hU v
    have hD:=actualOldOrdinaryGramL2MulVec432 (B-A) v
    have hsplit:(A-z•1)*ᵥ v=(B-z•1)*ᵥ v-(B-A)*ᵥ v:=by
      rw [←Matrix.sub_mulVec]
      congr 1
      abel
    change lo/2*actualOldOrdinaryGramL2Vec432 v≤actualOldOrdinaryGramL2Vec432 ((A-z•1)*ᵥ v) at hA0
    rw [hsplit] at hA0
    have hAB:=actualOldOrdinaryGramL2VecSub432 ((B-z•1)*ᵥ v) ((B-A)*ᵥ v)
    have hD':actualOldOrdinaryGramL2Vec432 ((B-A)*ᵥ v)≤lo/4*actualOldOrdinaryGramL2Vec432 v:=hD.trans
      (mul_le_mul_of_nonneg_right hB (actualOldOrdinaryGramL2VecNonneg432 _))
    linarith [hA0.trans hAB,hD']
  obtain ⟨h,h'⟩:=actualOldOrdinaryGramInverseFromFloor432 (B-z•1) (lo/4) (by positivity) hh
  exact ⟨h,by simpa [inv_div] using h'⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramContourDistance432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramHermitianDotReal432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramContourVectorFloor432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramInverseFromFloor432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramContourPerturbInverse432
