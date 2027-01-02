import Paper.Average
/-! Finite weighted source multi-affinity, using the literal Gaussian
and no pointwise inverse. Native candidate, not a verified receipt. -/
set_option autoImplicit false
noncomputable section
namespace Paper.CutComparison
open Matrix Finset Paper
open scoped BigOperators
variable {n:Type*}[Fintype n][DecidableEq n]
lemma form_scale_exact (z:ℂ)(A:Matrix n n ℂ):form (z•A)=z•form A:=by
  unfold form
  simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  module

lemma grassExp_square_zero {x:Grass n}(hx:x*x=0)(hn:0<Fintype.card n):
    grassExp x=1+x:=by
  rw [←exp_extend (x:=x) (by
    have hbody:body x*body x=0:=by rw [←map_mul,hx,map_zero]
    exact mul_self_eq_zero.mp hbody) (K:=max 2 (Fintype.card n+1)) (le_max_right ..)]
  have hk:2≤max 2 (Fintype.card n+1):=le_max_left ..
  rw [←sum_subset (range_mono hk)]
  · norm_num [Finset.sum_range_succ]
  · intro k hm hnot
    have h2:2≤k:=by simp only [mem_range,not_lt] at hnot;exact hnot
    rw [pow_eq_zero_of_le h2 (by simpa [pow_two] using hx),smul_zero]
-- Literal two-source weighted Gaussian identity:
-- G(A)+zG(A+B)=(1+z)G(A+z/(1+z) B).
lemma weightedGaussian_one (A B:Matrix n n ℂ)(z:ℂ)
    (h:form B*form B=0)(hz:1+z≠0)(hn:0<Fintype.card n):
    gaussianOn A+z•gaussianOn (A+B)=
      (1+z)•gaussianOn (A+(z/(1+z))•B):=by
  change grassExp (form A)+z•grassExp (form (A+B))=_
  rw [form_add,exp_add (form_even A) (form_even B) (form_body A) (form_body B)]
  change _=(1+z)•grassExp (form (A+(z/(1+z))•B))
  rw [form_add,exp_add (form_even A) (form_even _) (form_body A) (form_body _),
      grassExp_square_zero h hn,form_scale_exact]
  have hs:(z/(1+z)•form B)*(z/(1+z)•form B)=0:=by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,h,smul_zero]
  rw [grassExp_square_zero hs hn]
  simp only [mul_add,mul_one,mul_smul_comm,smul_add,smul_smul]
  have he:(1+z)*(z/(1+z))=z:=by field_simp
  rw [he,add_smul,one_smul]
  abel

-- Recursive weighted occupancy of a finite ordered list of rank2
-- skew directions; no commutative or determinant approximation.
def occupancyGaussian (A:Matrix n n ℂ)(L:List (ℂ×Matrix n n ℂ)):Grass n:=
  match L with
  | []=>gaussianOn A
  | (z,B)::R=>occupancyGaussian A R + z•occupancyGaussian (A+B) R
def occupancyPrefactor (L:List (ℂ×Matrix n n ℂ)):ℂ:=
  (L.map fun x=>1+x.1).prod
def occupancyMean (L:List (ℂ×Matrix n n ℂ)):Matrix n n ℂ:=
  (L.map fun x=>(x.1/(1+x.1))•x.2).sum
lemma occupancyGaussian_exact (A:Matrix n n ℂ)(L:List (ℂ×Matrix n n ℂ))
    (h:∀ x∈L,form x.2*form x.2=0)(hz:∀ x∈L,1+x.1≠0)
    (hn:0<Fintype.card n):
    occupancyGaussian A L=occupancyPrefactor L•gaussianOn (A+occupancyMean L):=by
  induction L generalizing A with
  | nil=> simp [occupancyGaussian,occupancyPrefactor,occupancyMean]
  | cons x R ih=>
    obtain ⟨z,B⟩:=x
    have hb:=h (z,B) (List.mem_cons_self ..)
    have hzB:=hz (z,B) (List.mem_cons_self ..)
    have hr(u)(hu:u∈R):form u.2*form u.2=0:=h u (List.mem_cons_of_mem _ hu)
    have hzR(u)(hu:u∈R):1+u.1≠0:=hz u (List.mem_cons_of_mem _ hu)
    simp only [occupancyGaussian,occupancyPrefactor,List.map_cons,List.prod_cons,
      occupancyMean,List.sum_cons]
    rw [ih A hr hzR,ih (A+B) hr hzR]
    change occupancyPrefactor R•gaussianOn (A+occupancyMean R)+
      z•(occupancyPrefactor R•gaussianOn ((A+B)+occupancyMean R))=_
    rw [show A+B+occupancyMean R=A+occupancyMean R+B by abel,smul_comm,
      ←smul_add,weightedGaussian_one _ _ _ hb hzB hn,smul_smul]
    congr 1
    · ring
    · abel
end Paper.CutComparison
