import XuGap.OriginalActualWindowGramSource944

/-! Original November Lemma 10.5 active local patch sum. The local
flat axial/Poincare bound and actual guarded curved-row perturbation
are physical inputs; summation uses exactly the actual selected Rows
and physical active projection, not a substitute global Hessian.
No global weak-field cap is assumed outside the actual active patches. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open scoped BigOperators
open XuGap.Sprint19
variable {I G R:Type*} [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R]

omit [Fintype G] [DecidableEq G] in
theorem selectedActualPatchSum944 (S:Finset G) (patch:G→Finset R)
    (f:R→ℝ) (hf:∀ r,0≤f r) (J:ℕ)
    (h:∀ r,(S.filter (fun e=>r∈patch e)).card≤J):
    (∑ e∈S,∑ r∈patch e,f r)≤(J:ℝ)*(∑ r,f r):=by
  classical
  have he (e:G):(∑ r∈patch e,f r)=∑ r:R,if r∈patch e then f r else 0:=by
    rw [←Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h r) (hf r)

def actualSelectedRowRead944 (w:Windows I G) (A:Rows G R) (v:G→ℝ) (r:R):ℝ:=
  ∑ x,w.coeff A r x*v x

def actualSelectedActiveMass944 (w:Windows I G) (v:G→ℝ):ℝ:=
  ∑ x∈w.active,(v x)^2

def actualSelectedRowsEnergy944 (w:Windows I G) (A:Rows G R) (v:G→ℝ):ℝ:=
  ∑ r,(actualSelectedRowRead944 w A v r)^2

/-- Local bound must use actual selected primitive row sets; every
crossing contributor included. Perturbation measured only on actual
active guard patches, all local gauge color actions are isometric. -/
theorem originalActualSelectedActiveGap944 (w:Windows I G) (A:Rows G R)
    (v:G→ℝ) (rows:G→Finset R) (coords:G→Finset G) (B t:ℝ) (J K:ℕ)
    (hB:0≤B)
    (hcoords:∀ e∈w.active,coords e⊆w.active)
    (hrows:∀ r,(w.active.filter (fun e=>r∈rows e)).card≤J)
    (hcoord:∀ x,(w.active.filter (fun e=>x∈coords e)).card≤K)
    (hsmall:B*t^2*(K:ℝ)≤1/2)
    (hlocal:∀ e∈w.active,(v e)^2≤
      B*((∑ r∈rows e,(actualSelectedRowRead944 w A v r)^2)+
        t^2*(∑ x∈coords e,(v x)^2))):
    actualSelectedActiveMass944 w v≤2*B*(J:ℝ)*actualSelectedRowsEnergy944 w A v:=by
  have hsum:=Finset.sum_le_sum (s:=w.active) fun e he=>hlocal e he
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←mul_assoc] at hsum
  have hr:=selectedActualPatchSum944 w.active rows
    (fun r=>(actualSelectedRowRead944 w A v r)^2) (fun _=>sq_nonneg _) J hrows
  let f:G→ℝ:=fun x=>if x∈w.active then (v x)^2 else 0
  have hf:∀ x,0≤f x:=by intro x;unfold f;split <;> positivity
  have he(e:G)(hh:e∈w.active):(∑ x∈coords e,(v x)^2)=∑ x∈coords e,f x:=by
    apply Finset.sum_congr rfl
    intro x hx
    simp [f,hcoords e hh hx]
  have hleft:(∑ e∈w.active,∑ x∈coords e,(v x)^2)=∑ e∈w.active,∑ x∈coords e,f x:=
    Finset.sum_congr rfl he
  have hc:=selectedActualPatchSum944 w.active coords f hf K hcoord
  rw [←hleft] at hc
  have hf_sum:(∑ x:G,f x)=actualSelectedActiveMass944 w v:=by
    unfold f actualSelectedActiveMass944
    rw [←Finset.sum_filter]
    congr
    simp
  rw [hf_sum] at hc
  have h1:=mul_le_mul_of_nonneg_left hr hB
  have h2:=mul_le_mul_of_nonneg_left hc (mul_nonneg hB (sq_nonneg t))
  have hn:0≤actualSelectedActiveMass944 w v:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h3:=mul_le_mul_of_nonneg_right hsmall hn
  simp only [actualSelectedActiveMass944,actualSelectedRowsEnergy944] at h1 h2 hn h3 ⊢
  nlinarith only [hsum,h1,h2,h3]

#print axioms selectedActualPatchSum944
#print axioms originalActualSelectedActiveGap944
end XuGap.MagneticGrid
