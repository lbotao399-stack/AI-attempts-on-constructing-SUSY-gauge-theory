import OriginalActualNativeFaceSelectorBall851
import OriginalActualPrincipalPathPower851
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Uniform actual four-dimensional native periodic shell price.
Physical link/color slots inject into anchor plus finite orientation
label. The price uses literal native torus balls, NOT an assumed
abstract summability or volume-independent number of coordinates. -/
namespace XuGap.ActualNativeInverseShell851
open ActualNativeFaceSelectorBall851 ActualPrincipalPathPower851 Matrix
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {G:Type}[Fintype G][DecidableEq G]

def nativeShellConstant (a:ℝ):ℝ:=∑' k:ℕ,256*(1+(k:ℝ))^4*Real.exp (-a*k)

theorem nativeShellSummable (a:ℝ)(ha:0<a):
    Summable (fun k:ℕ=>256*(1+(k:ℝ))^4*Real.exp (-a*k)):=by
  let q:=Real.exp (-a)
  have hq:0<q:=Real.exp_pos _
  have hql:q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have h:=summable_pow_mul_geometric_of_norm_lt_one 4 (show ‖q‖<1 by simpa [Real.norm_eq_abs,abs_of_pos hq] using hql)
  have hshift:Summable (fun k:ℕ=>((k+1:ℕ):ℝ)^4*q^(k+1)):=(summable_nat_add_iff 1).mpr h
  have hscale:=hshift.mul_left (256/q)
  have hfun:(fun k:ℕ=>256*(1+(k:ℝ))^4*Real.exp (-a*k))=
      (fun k:ℕ=>(256/q)*(((k+1:ℕ):ℝ)^4*q^(k+1))):=by
    funext k
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,show Real.exp (-a*(k:ℝ))=q^k by
      dsimp [q]; rw [←Real.exp_nat_mul]; congr 1; ring]
    rw [add_comm 1 (k:ℝ)]
    field_simp [hq.ne']
  rw [hfun]
  exact hscale

omit [DecidableEq G] in
theorem actualNativeShellSum (anchor:G→Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))(x:G)(a:ℝ)(ha:0<a):
    ∑ y:G,Real.exp (-a*(nativeSupDist (anchor x) (anchor y):ℝ))≤nativeShellConstant a:=by
  classical
  let D:G→ℕ:=fun y=>nativeSupDist (anchor x) (anchor y)
  let S:=Finset.univ.image D
  let f:=fun k:ℕ=>256*(1+(k:ℝ))^4*Real.exp (-a*k)
  have hs:=nativeShellSummable a ha
  have hmaps:∀ y∈(Finset.univ:Finset G),D y∈S:=by intro y _; exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  have he:(∑ y:G,Real.exp (-a*(D y:ℝ)))=
      ∑ k∈S,∑ y∈(Finset.univ:Finset G).filter (fun y=>D y=k),Real.exp (-a*(D y:ℝ)):=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun y=>Real.exp (-a*(D y:ℝ)))).symm
  change (∑ y:G,Real.exp (-a*(D y:ℝ)))≤_
  rw [he]
  calc
    _≤∑ k∈S,f k:=by
      apply Finset.sum_le_sum
      intro k _
      let C:=(Finset.univ:Finset G).filter (fun y=>D y=k)
      have hsub:C⊆ActualFailedSelectorWitnessPrice851.ball (faceDist anchor) x (k:ℝ):=by
        intro y hy
        have hh: D y=k:=(Finset.mem_filter.mp hy).2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,by simp [faceDist,D] at hh ⊢; exact_mod_cast hh.le⟩
      have hc0:(C.card:ℝ)≤((ActualFailedSelectorWitnessPrice851.ball (faceDist anchor) x (k:ℝ)).card:ℝ):=by
        exact_mod_cast Finset.card_le_card hsub
      have hc:(C.card:ℝ)≤256*(1+(k:ℝ))^4:=
        hc0.trans (faceBallCard anchor orient hinj x k (by positivity))
      have hsum:∑ y∈C,Real.exp (-a*(D y:ℝ))=(C.card:ℝ)*Real.exp (-a*(k:ℝ)):=by
        calc
          _=∑ y∈C,Real.exp (-a*(k:ℝ)):=Finset.sum_congr rfl (fun y hy=>by rw [(Finset.mem_filter.mp hy).2])
          _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
      change (∑ y∈C,Real.exp (-a*(D y:ℝ)))≤_
      rw [hsum]
      exact mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
    _≤_:=hs.sum_le_tsum S (fun k _=>by positivity)

omit [DecidableEq G] in
theorem actualNativeMetricShell (anchor:G→Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))(d:G→G→ℝ)(a L b:ℝ)
    (ha:0<a)(hL:0<L)
    (hmetric:∀ x y,(nativeSupDist (anchor x) (anchor y):ℝ)≤L*d x y+b)(x:G):
    ∑ y:G,Real.exp (-a*d x y)≤Real.exp (a*b/L)*nativeShellConstant (a/L):=by
  have h1:∀ y:G,Real.exp (-a*d x y)≤Real.exp (a*b/L)*
       Real.exp (-(a/L)*(nativeSupDist (anchor x) (anchor y):ℝ)):=by
    intro y
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left (hmetric x y) (div_nonneg ha.le hL.le)
    have he:(a/L)*(L*d x y+b)=a*d x y+a*b/L:=by field_simp
    rw [he] at hh
    linarith only [hh]
  calc
    _≤∑ y:G,Real.exp (a*b/L)*Real.exp (-(a/L)*(nativeSupDist (anchor x) (anchor y):ℝ)):=
      Finset.sum_le_sum (fun y _=>h1 y)
    _≤_:=by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (actualNativeShellSum anchor orient hinj x (a/L) (div_pos ha hL)) (Real.exp_nonneg _)

end
end XuGap.ActualNativeInverseShell851
#print axioms XuGap.ActualNativeInverseShell851.nativeShellSummable
#print axioms XuGap.ActualNativeInverseShell851.actualNativeShellSum
#print axioms XuGap.ActualNativeInverseShell851.actualNativeMetricShell
