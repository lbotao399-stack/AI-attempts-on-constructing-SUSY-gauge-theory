import LiteralFiniteHeatAllSources
/-! The literal rank-two increment is a decomposable exterior pair,
with the actual antiunitary partner and source congruence. Candidate. -/
set_option autoImplicit false
noncomputable section
namespace Paper.CutComparison
open Matrix Finset Paper
open scoped BigOperators
variable {n:Type*}[Fintype n][DecidableEq n]
def pairForm (a b:n→ℂ):Matrix n n ℂ:=Matrix.of fun i j=>a i*b j-b i*a j
def linearLetter (a:n→ℂ):Grass n:=∑ i,a i•gen i
lemma linearLetter_eq (a:n→ℂ):linearLetter a=ExteriorAlgebra.ι ℂ a:=by
  unfold linearLetter gen
  rw [←map_sum]
  congr 1
  ext i
  simp [Pi.single_apply]
lemma linearLetter_square (a:n→ℂ):linearLetter a*linearLetter a=0:=by
  rw [linearLetter_eq]
  exact ExteriorAlgebra.ι_sq_zero _ _
lemma linearLetter_anti(a b:n→ℂ):linearLetter a*linearLetter b= -(linearLetter b*linearLetter a):=by
  have h:=linearLetter_square (a+b)
  have hs:linearLetter (a+b)=linearLetter a+linearLetter b:=by
    simp [linearLetter_eq,map_add]
  rw [hs,add_mul,mul_add,mul_add,linearLetter_square,linearLetter_square,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h
lemma form_pairForm (a b:n→ℂ):form (pairForm a b)=linearLetter a*linearLetter b:=by
  unfold form pairForm
  simp only [Matrix.of_apply,sub_smul,sum_sub_distrib]
  have h(a b:n→ℂ):
      (∑ i,∑ j,(a i*b j)•(gen i*gen j))=linearLetter a*linearLetter b:=by
    unfold linearLetter
    simp_rw [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [h,h,linearLetter_anti b a,sub_neg_eq_add,←two_smul ℂ,smul_smul]
  norm_num
lemma form_pairForm_sq (a b:n→ℂ):
    form (pairForm a b)*form (pairForm a b)=0:=by
  rw [form_pairForm,mul_assoc _ _ (linearLetter a*linearLetter b),
    ←mul_assoc (linearLetter b),linearLetter_anti b a,neg_mul,
    ←mul_assoc (linearLetter a),←mul_assoc (linearLetter a),
    linearLetter_square,zero_mul,zero_mul,neg_zero]

variable {l:Type*}[Fintype l][DecidableEq l]
lemma pairForm_congruence (R:Matrix n l ℂ)(a b:n→ℂ):
    Rᵀ*pairForm a b*R=pairForm (Rᵀ*ᵥa) (Rᵀ*ᵥb):=by
  ext i j
  unfold pairForm
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,mulVec,dotProduct]
  simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib,mul_sum,sum_mul]
  rw [sum_comm]
  apply congrArg₂ (·-·)
  · refine sum_congr rfl fun x _=>?_
    apply sum_congr rfl
    intro y _
    ring
  · refine sum_congr rfl fun x _=>?_
    apply sum_congr rfl
    intro y _
    ring
lemma congruence_pairForm_sq (R:Matrix n l ℂ)(a b:n→ℂ):
    form (Rᵀ*pairForm a b*R)*form (Rᵀ*pairForm a b*R)=0:=by
  rw [pairForm_congruence]
  exact form_pairForm_sq _ _

def rankPair (u v:n→ℂ):Matrix n n ℂ:=
    Matrix.of fun i j=>u i*star (u j)+v i*star (v j)
lemma antiunitary_increment (J:Matrix n n ℂ)(u v:n→ℂ)
    (hu:J*ᵥu=fun i=>star (v i))(hv:J*ᵥv=fun i=>-star (u i)):
    J*rankPair u v=pairForm (fun i=>star (v i)) (fun i=>star (u i)):=by
  ext i j
  change (∑ k,J i k*(u k*star (u j)+v k*star (v j)))=_
  simp only [pairForm,Matrix.of_apply,mul_add,Finset.sum_add_distrib]
  simp_rw [←mul_assoc,←Finset.sum_mul]
  change (J*ᵥu) i*star (u j)+(J*ᵥv) i*star (v j)=_
  rw [hu,hv]
  simp only [Pi.neg_apply,neg_mul,add_neg_eq_sub]

lemma actual_pair_increment_sq (R:Matrix n l ℂ)(J:Matrix n n ℂ)(u v:n→ℂ)
    (hu:J*ᵥu=fun i=>star (v i))(hv:J*ᵥv=fun i=>-star (u i)):
    form (Rᵀ*(J*rankPair u v)*R)*form (Rᵀ*(J*rankPair u v)*R)=0:=by
  rw [antiunitary_increment J u v hu hv]
  exact congruence_pairForm_sq R _ _
end Paper.CutComparison
