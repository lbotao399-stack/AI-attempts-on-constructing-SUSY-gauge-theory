import ActualPortBerezinCovariance432
import ActualPortGrassmannCongruence432
/-! A finite exterior polynomial's exact number of variables in a named
index subset. By literal Berezin substitution equivariance, only the
subset's full degree can survive top integration. No Gaussian inverse
or nonzero denominator is needed. -/
namespace Paper
open Matrix Finset YM YM.CF
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 700000

def actualPortSubsetScale432(s:Finset n):Matrix n n ℂ:=diagonal fun i=>if i∈s then 2 else 1

def actualPortSubsetSubst432(R:Op n):actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 n:=ExteriorAlgebra.map Rᵀ.toLin'

def actualPortSubsetDegree432(s:Finset n)(d:ℕ)(x:actualPortGrass432 n):Prop:=
    actualPortSubsetSubst432 (actualPortSubsetScale432 s) x=(2:ℂ)^d • x

theorem actualPortSubsetDegreeGen432(s:Finset n)(i:n):
    actualPortSubsetDegree432 s (if i∈s then 1 else 0) (actualPortGrassGen432 i):=by
  unfold actualPortSubsetDegree432 actualPortSubsetScale432
  rw [actualPortSubsetSubst432,actualPortGrassMapGen432]
  simp only [Matrix.transpose_apply,Matrix.diagonal_apply,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]
  by_cases h:i∈s <;> simp [h]

theorem actualPortSubsetDegreeOne432(s:Finset n):actualPortSubsetDegree432 s 0 (1:actualPortGrass432 n):=by
  simp [actualPortSubsetDegree432]

theorem actualPortSubsetDegreeZero432(s:Finset n)(d:ℕ):actualPortSubsetDegree432 s d (0:actualPortGrass432 n):=by
  simp [actualPortSubsetDegree432]

theorem actualPortSubsetDegreeMul432(s:Finset n){a b:ℕ}{x y:actualPortGrass432 n}
    (hx:actualPortSubsetDegree432 s a x)(hy:actualPortSubsetDegree432 s b y):
    actualPortSubsetDegree432 s (a+b) (x*y):=by
  unfold actualPortSubsetDegree432 at *
  rw [map_mul,hx,hy,smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]

theorem actualPortSubsetDegreeAdd432(s:Finset n){d:ℕ}{x y:actualPortGrass432 n}
    (hx:actualPortSubsetDegree432 s d x)(hy:actualPortSubsetDegree432 s d y):
    actualPortSubsetDegree432 s d (x+y):=by
  unfold actualPortSubsetDegree432 at *
  rw [map_add,hx,hy,smul_add]

theorem actualPortSubsetDegreeSMul432(s:Finset n){d:ℕ}{x:actualPortGrass432 n}
    (hx:actualPortSubsetDegree432 s d x)(a:ℂ):actualPortSubsetDegree432 s d (a • x):=by
  unfold actualPortSubsetDegree432 at *
  rw [map_smul,hx,smul_smul,smul_smul,mul_comm a]

theorem actualPortSubsetDegreePow432(s:Finset n){d:ℕ}{x:actualPortGrass432 n}
    (hx:actualPortSubsetDegree432 s d x)(k:ℕ):actualPortSubsetDegree432 s (d*k) (x^k):=by
  induction k with
  | zero => simpa using actualPortSubsetDegreeOne432 s
  | succ k ih => rw [pow_succ,Nat.mul_succ];exact actualPortSubsetDegreeMul432 s ih hx

theorem actualPortSubsetDegreeSum432{ι:Type*}(s:Finset n)(d:ℕ)(I:Finset ι)(f:ι→actualPortGrass432 n)
    (hf:∀i∈I,actualPortSubsetDegree432 s d (f i)):
    actualPortSubsetDegree432 s d (∑ i∈I,f i):=by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using actualPortSubsetDegreeZero432 s d
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact actualPortSubsetDegreeAdd432 s (hf i (mem_insert_self _ _)) (ih (fun j hj=>hf j (mem_insert_of_mem hj)))

theorem actualPortSubsetDegreeForm432(s:Finset n)(d:ℕ)(M:Matrix n n ℂ)
    (hM:∀i j,M i j≠0→(if i∈s then 1 else 0)+(if j∈s then 1 else 0)=d):
    actualPortSubsetDegree432 s d (actualPortGrassForm432 M):=by
  unfold actualPortGrassForm432
  apply actualPortSubsetDegreeSMul432
  apply actualPortSubsetDegreeSum432
  intro i hi
  apply actualPortSubsetDegreeSum432
  intro j hj
  by_cases h:M i j=0
  · rw [h,zero_smul]
    exact actualPortSubsetDegreeZero432 s d
  · apply actualPortSubsetDegreeSMul432
    rw [←hM i j h]
    exact actualPortSubsetDegreeMul432 s (actualPortSubsetDegreeGen432 s i) (actualPortSubsetDegreeGen432 s j)

theorem actualPortSubsetScaleDet432(s:Finset n):det (actualPortSubsetScale432 s)=(2:ℂ)^s.card:=by
  unfold actualPortSubsetScale432
  rw [Matrix.det_diagonal,←Finset.prod_filter]
  simpa using (Finset.prod_const (s:=s) (b:= (2:ℂ)))

theorem actualPortSubsetDegreeBerezinZero432(s:Finset n)(d:ℕ)(x:actualPortGrass432 n)
    (hx:actualPortSubsetDegree432 s d x)(hne:d≠s.card):actualPortBerezinLight432 x=0:=by
  have h:actualPortBerezinLight432 (actualPortSubsetSubst432 (actualPortSubsetScale432 s) x)=
      det (actualPortSubsetScale432 s)*actualPortBerezinLight432 x:=by
    rw [actualPortSubsetSubst432,actualPortBerezinMapApply432,LinearMap.det_toLin',Matrix.det_transpose]
  rw [hx,map_smul,actualPortSubsetScaleDet432,smul_eq_mul] at h
  have hp:(2:ℂ)^d≠(2:ℂ)^s.card:=by
    intro he
    have hh:(2:ℕ)^d=(2:ℕ)^s.card:=by exact_mod_cast he
    exact hne ((pow_right_strictMono₀ (show (1:ℕ)<2 by decide)).injective hh)
  by_contra hz
  exact hp (mul_right_cancel₀ hz h)
end
end Paper
#print axioms Paper.actualPortSubsetDegreeForm432
#print axioms Paper.actualPortSubsetScaleDet432
#print axioms Paper.actualPortSubsetDegreeBerezinZero432
