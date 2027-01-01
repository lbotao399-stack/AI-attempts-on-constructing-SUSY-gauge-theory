import ActualOldNativeSelectedGramBindingUnified432
import Mathlib.Tactic

/-! Actual full selected identity-completed Gram: exact row energy and
global coercivity from the true active local patch inequalities with
bounded row incidence. This is the original (10.17) selected gap,
not a separate per-window or per-component spectral assumption. -/
namespace XuGap.ActualFullGramEnergy851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851
open scoped BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R][DecidableEq R]

def selectedLinearValue (w:Windows I G)(A:Rows G R)(r:R)(u:G→ℝ):ℝ:=
  ∑ x:G,w.coeff A r x*u x

omit [Fintype G] [DecidableEq R] in
theorem fullGramHermitian (w:Windows I G)(A:Rows G R):(fullSelectedGram w A).IsHermitian:=by
  change (fullSelectedGram w A)ᴴ=fullSelectedGram w A
  ext x y
  by_cases h:x=y
  · subst y; simp [fullSelectedGram,Matrix.conjTranspose_apply]
  · simp [fullSelectedGram,Matrix.conjTranspose_apply,h,Ne.symm h,mul_comm]

omit [DecidableEq R] in
theorem actualGramEnergy (w:Windows I G)(A:Rows G R)(u:G→ℝ):
    u ⬝ᵥ ((fullSelectedGram w A) *ᵥ u)=
    (∑ r:R,(selectedLinearValue w A r u)^2)+∑ x∈Finset.univ\w.active,(u x)^2:=by
  classical
  unfold dotProduct Matrix.mulVec fullSelectedGram selectedLinearValue
  simp_rw [dotProduct,Finset.mul_sum]
  have hsplit:∀ x y:G,u x*((∑ r:R,w.coeff A r x*w.coeff A r y)+
      (if x∉w.active ∧ x=y then 1 else 0))*u y=
      (∑ r:R,(w.coeff A r x*u x)*(w.coeff A r y*u y))+
      (if x∉w.active ∧ x=y then (u x)^2 else 0):=by
    intro x y
    rw [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
    have hh:(∑ r:R,(u x*(w.coeff A r x*w.coeff A r y))*u y)=
      ∑ r:R,(w.coeff A r x*u x)*(w.coeff A r y*u y):=by
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hh]
    by_cases hh':x∉w.active ∧ x=y
    · simp [hh',pow_two]
    · simp [hh']
  have hstep:(∑ x:G,∑ y:G,u x*(((∑ r:R,w.coeff A r x*w.coeff A r y)+
      if x∉w.active ∧ x=y then 1 else 0)*u y))=
      (∑ x:G,∑ y:G,∑ r:R,(w.coeff A r x*u x)*(w.coeff A r y*u y))+
      ∑ x:G,∑ y:G,if x∉w.active ∧ x=y then (u x)^2 else 0:=by
    calc
      _=∑ x:G,∑ y:G,u x*((∑ r:R,w.coeff A r x*w.coeff A r y)+
          (if x∉w.active ∧ x=y then 1 else 0))*u y:=by
        simp only [mul_assoc]
      _=_:=by simp_rw [hsplit,Finset.sum_add_distrib]
  rw [hstep]
  have hrows:(∑ x:G,∑ y:G,∑ r:R,(w.coeff A r x*u x)*(w.coeff A r y*u y))=
      ∑ r:R,(∑ x:G,w.coeff A r x*u x)^2:=by
    have he:(∑ x:G,∑ y:G,∑ r:R,(w.coeff A r x*u x)*(w.coeff A r y*u y))=
      ∑ x:G,∑ r:R,∑ y:G,(w.coeff A r x*u x)*(w.coeff A r y*u y):=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    rw [he,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
  rw [hrows]
  congr 1
  have hdiag:∀ x:G,(∑ y:G,if x∉w.active ∧ x=y then (u x)^2 else 0)=
        if x∉w.active then (u x)^2 else 0:=by
    intro x
    by_cases h:x∈w.active
    · simp [h]
    · simp [h]
  simp_rw [hdiag]
  simp [Finset.sum_filter,show (Finset.univ\w.active)=(Finset.univ:Finset G).filter (fun x=>x∉w.active) by ext x; simp]

theorem actualPatchIncidence {S T:Type}[Fintype T][DecidableEq T]
    (active:Finset S)(patch:S→Finset T)(f:T→ℝ)(hf:∀ t,0≤f t)(N:ℕ)
    (hInc:∀ r:T,(active.filter (fun x=>r∈patch x)).card≤N):
    ∑ x∈active,∑ r∈patch x,f r≤(N:ℝ)*(∑ r:T,f r):=by
  classical
  calc
    _=∑ r:T,((active.filter (fun x=>r∈patch x)).card:ℝ)*f r:=by
      have he:∀ x:S,∑ r∈patch x,f r=∑ r:T,if r∈patch x then f r else 0:=by
        intro x
        rw [←Finset.sum_filter]
        congr 1; ext r; simp
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [←Finset.sum_filter]
      simp [Finset.sum_const,nsmul_eq_mul]
    _≤_:=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _=>mul_le_mul_of_nonneg_right (by exact_mod_cast hInc r) (hf r))

theorem actualLocalPatchSum (w:Windows I G)(A:Rows G R)(patch:G→Finset R)(C:ℝ)(N:ℕ)(hC:0≤C)
    (hInc:∀ r:R,(w.active.filter (fun x=>r∈patch x)).card≤N)
    (u:G→ℝ)
    (hLocal:∀ x∈w.active,(u x)^2≤C*(∑ r∈patch x,(selectedLinearValue w A r u)^2)):
    ∑ x∈w.active,(u x)^2≤C*(N:ℝ)*(∑ r:R,(selectedLinearValue w A r u)^2):=by
  calc
    _≤∑ x∈w.active,C*(∑ r∈patch x,(selectedLinearValue w A r u)^2):=Finset.sum_le_sum hLocal
    _=C*(∑ x∈w.active,∑ r∈patch x,(selectedLinearValue w A r u)^2):=by rw [Finset.mul_sum]
    _≤C*((N:ℝ)*(∑ r:R,(selectedLinearValue w A r u)^2)):=
      mul_le_mul_of_nonneg_left (actualPatchIncidence w.active patch _ (fun _=>sq_nonneg _) N hInc) hC
    _=_:=by ring

omit [DecidableEq R] in
theorem actualSelectedGlobalGap (w:Windows I G)(A:Rows G R)(C m:ℝ)
    (hm:0≤m)(hm1:m≤1)(hscale:m*C≤1)
    (hGlobal:∀ u:G→ℝ,(∑ x∈w.active,(u x)^2)≤C*(∑ r:R,(selectedLinearValue w A r u)^2)):
    (fullSelectedGram w A-m•(1:Matrix G G ℝ)).PosSemidef:=by
  have hH:(fullSelectedGram w A).IsHermitian:=fullGramHermitian w A
  have hId:(m•(1:Matrix G G ℝ)).IsHermitian:=Matrix.isHermitian_one.smul (show IsSelfAdjoint m from rfl)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH.sub hId,fun u=>?_⟩
  rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
  simp only [star_trivial,smul_eq_mul]
  rw [actualGramEnergy]
  have hsq:u ⬝ᵥ u=∑ i:G,(u i)^2:=by simp [dotProduct,pow_two]
  rw [hsq]
  have htot:(∑ i:G,(u i)^2)=(∑ x∈w.active,(u x)^2)+∑ x∈Finset.univ\w.active,(u x)^2:=by
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ _)]
  rw [htot,mul_add]
  have hA:=hGlobal u
  have hE:0≤∑ r:R,(selectedLinearValue w A r u)^2:=Finset.sum_nonneg (fun r _=>sq_nonneg _)
  have hK:0≤∑ x∈Finset.univ\w.active,(u x)^2:=Finset.sum_nonneg (fun x _=>sq_nonneg _)
  have h1:m*(∑ x∈w.active,(u x)^2)≤∑ r:R,(selectedLinearValue w A r u)^2:=by
    calc
      _≤m*(C*(∑ r:R,(selectedLinearValue w A r u)^2)):=mul_le_mul_of_nonneg_left hA hm
      _=(m*C)*(∑ r:R,(selectedLinearValue w A r u)^2):=by ring
      _≤_:=mul_le_of_le_one_left hE hscale
  have h2:=mul_le_of_le_one_left hK hm1
  linarith

theorem actualSelectedFullGap (w:Windows I G)(A:Rows G R)(patch:G→Finset R)(C m:ℝ)(N:ℕ)
    (hC:0≤C)(hm:0≤m)(hm1:m≤1)(hscale:m*C*(N:ℝ)≤1)
    (hInc:∀ r:R,(w.active.filter (fun x=>r∈patch x)).card≤N)
    (hLocal:∀ u:G→ℝ,∀ x∈w.active,(u x)^2≤C*(∑ r∈patch x,(selectedLinearValue w A r u)^2)):
    (fullSelectedGram w A-m•(1:Matrix G G ℝ)).PosSemidef:=by
  apply actualSelectedGlobalGap w A (C*(N:ℝ)) m hm hm1 (by nlinarith)
  intro u
  exact actualLocalPatchSum w A patch C N hC hInc u (hLocal u)

theorem actualSelectedFullGapWithError (w:Windows I G)(A:Rows G R)
    (patch:G→Finset R)(errPatch:G→Finset G)(C E m:ℝ)(N Nerr:ℕ)
    (hC:0≤C)(hE:0≤E)(hm:0≤m)(hm1:m≤1)(hscale:m*(2*C*(N:ℝ))≤1)
    (hsmall:E*(Nerr:ℝ)≤1/2)
    (hInc:∀ r:R,(w.active.filter (fun x=>r∈patch x)).card≤N)
    (hIncErr:∀ y:G,(w.active.filter (fun x=>y∈errPatch x)).card≤Nerr)
    (hLocal:∀ u:G→ℝ,∀ x∈w.active,(u x)^2≤C*(∑ r∈patch x,(selectedLinearValue w A r u)^2)+
       E*(∑ y∈errPatch x,if y∈w.active then (u y)^2 else 0)):
    (fullSelectedGram w A-m•(1:Matrix G G ℝ)).PosSemidef:=by
  classical
  apply actualSelectedGlobalGap w A (2*C*(N:ℝ)) m hm hm1 hscale
  intro u
  let f:G→ℝ:=fun y=>if y∈w.active then (u y)^2 else 0
  have hf:∀ y,0≤f y:=by intro y; dsimp [f]; split <;> positivity
  have heq:(∑ y:G,f y)=∑ y∈w.active,(u y)^2:=by simp [f]
  have h1:=actualPatchIncidence w.active patch (fun r=>(selectedLinearValue w A r u)^2)
    (fun _=>sq_nonneg _) N hInc
  have h2:=actualPatchIncidence w.active errPatch f hf Nerr hIncErr
  rw [heq] at h2
  have hsum: (∑ x∈w.active,(u x)^2)≤
      C*(∑ x∈w.active,∑ r∈patch x,(selectedLinearValue w A r u)^2)+
      E*(∑ x∈w.active,∑ y∈errPatch x,f y):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (hLocal u)
  have hpre:=hsum.trans (add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hE))
  have hn:0≤∑ x∈w.active,(u x)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hpay:=mul_le_mul_of_nonneg_right hsmall hn
  nlinarith only [hpre,hpay]

end
end XuGap.ActualFullGramEnergy851
#print axioms XuGap.ActualFullGramEnergy851.fullGramHermitian
#print axioms XuGap.ActualFullGramEnergy851.actualGramEnergy
#print axioms XuGap.ActualFullGramEnergy851.actualLocalPatchSum
#print axioms XuGap.ActualFullGramEnergy851.actualPatchIncidence
#print axioms XuGap.ActualFullGramEnergy851.actualSelectedGlobalGap
#print axioms XuGap.ActualFullGramEnergy851.actualSelectedFullGap
#print axioms XuGap.ActualFullGramEnergy851.actualSelectedFullGapWithError
