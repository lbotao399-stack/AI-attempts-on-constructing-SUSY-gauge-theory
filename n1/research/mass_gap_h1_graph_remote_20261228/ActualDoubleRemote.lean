import XuGap.ActualDoublePowerCore
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (D : Submodule ℂ H)
def actualDoubleDiagonal (N M : Module.End ℂ D) : Module.End ℂ (actualDoubleDomain D) where
  toFun x := actualDoublePair D (N (actualDoubleFst D x)) (M (actualDoubleSnd D x))
  map_add' x y := by
    apply Subtype.ext
    rw [Submodule.coe_add]
    have hf : actualDoubleFst D (x+y) = actualDoubleFst D x+actualDoubleFst D y := rfl
    have hs : actualDoubleSnd D (x+y) = actualDoubleSnd D x+actualDoubleSnd D y := rfl
    simp only [actualDoublePair,Subtype.coe_mk,hf,hs,map_add,Submodule.coe_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    rw [Submodule.coe_smul]
    have hf : actualDoubleFst D (c • x) = c • actualDoubleFst D x := rfl
    have hs : actualDoubleSnd D (c • x) = c • actualDoubleSnd D x := rfl
    simp only [actualDoublePair,Subtype.coe_mk,hf,hs,map_smul,Submodule.coe_smul]
    rfl


theorem actualDoubleDiagonal_pair (A B : Module.End ℂ D) (x y : D) :
    actualDoubleDiagonal D A B (actualDoublePair D x y) = actualDoublePair D (A x) (B y) := rfl

theorem actualDoubleDiag_pow_pair (N : Module.End ℂ D) (r : ℕ) (x y : D) :
    ((actualDoubleDiag D N)^r) (actualDoublePair D x y) = actualDoublePair D ((N^r) x) ((N^r) y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih,actualDoubleDiag_pair,
      pow_succ',Module.End.mul_apply,Module.End.mul_apply]

theorem actualDoubleOff_remote_commute (F G Q : Module.End ℂ D) (c : ℂ) (hc : c*c=1)
    (hF : Q*F = c • (F*Q)) (hG : Q*G = c • (G*Q)) :
    Commute (actualDoubleOff D (-G) F) (actualDoubleDiagonal D Q (c • Q)) := by
  show actualDoubleOff D (-G) F * actualDoubleDiagonal D Q (c • Q) =
    actualDoubleDiagonal D Q (c • Q) * actualDoubleOff D (-G) F
  ext x
  rw [← actualDoublePair_eta D x]
  simp only [Module.End.mul_apply,actualDoubleDiagonal_pair,actualDoubleOff_pair,
    LinearMap.neg_apply,LinearMap.smul_apply,map_neg,map_smul]
  have hg := DFunLike.congr_fun hG (actualDoubleSnd D x)
  have hf := DFunLike.congr_fun hF (actualDoubleFst D x)
  simp only [Module.End.mul_apply,LinearMap.smul_apply] at hg hf
  rw [hg,hf,smul_smul,hc,one_smul,smul_neg]

theorem actualDoubleDiagonal_smooth_bound (N Q : Module.End ℂ D) (c : ℂ) (m : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hc : ‖c‖ ≤ 1)
    (hQ : ∀ x : D, ‖Q x‖ ≤ C*‖(N^m) x‖) :
    ∀ x : actualDoubleDomain D, ‖actualDoubleDiagonal D Q (c • Q) x‖ ≤
      (2*C)*‖((actualDoubleDiag D N)^m) x‖ := by
  intro x
  let u := actualDoubleFst D x
  let v := actualDoubleSnd D x
  have hpow : ((actualDoubleDiag D N)^m) x = actualDoublePair D ((N^m) u) ((N^m) v) := by
    conv_lhs => rw [← actualDoublePair_eta D x]
    exact actualDoubleDiag_pow_pair D N m u v
  have hu : ‖(N^m) u‖ ≤ ‖((actualDoubleDiag D N)^m) x‖ := by
    rw [hpow]
    exact WithLp.norm_fst_le H (actualDoublePair D ((N^m) u) ((N^m) v):GraphSpace H)
  have hv : ‖(N^m) v‖ ≤ ‖((actualDoubleDiag D N)^m) x‖ := by
    rw [hpow]
    exact WithLp.norm_snd_le H (actualDoublePair D ((N^m) u) ((N^m) v):GraphSpace H)
  have h1 := (hQ u).trans (mul_le_mul_of_nonneg_left hu hC)
  have h2 := (hQ v).trans (mul_le_mul_of_nonneg_left hv hC)
  have h2' : ‖(c • Q) v‖ ≤ C*‖((actualDoubleDiag D N)^m) x‖ := by
    rw [LinearMap.smul_apply,norm_smul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using h2)
  change ‖graphPair (Q u:H) ((c • Q) v:H)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [graphPair_norm]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (pow_le_pow_left₀ (norm_nonneg _) h2' 2)).trans ?_
  nlinarith [sq_nonneg (C*‖((actualDoubleDiag D N)^m) x‖)]

#print axioms XuGap.actualDoubleDiagonal_pair
#print axioms XuGap.actualDoubleDiag_pow_pair
#print axioms XuGap.actualDoubleOff_remote_commute
#print axioms XuGap.actualDoubleDiagonal_smooth_bound
end XuGap
