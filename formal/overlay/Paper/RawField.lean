import Paper.PfSign
import Paper.SourceRecursion
import YM.CF.Sedge.Craft

/-! # The ordered Fock identity through zero modes

Evaluate a Grassmann polynomial by the CAR, and derive its right
integration-by-parts identity between the two occupied lines. The
top word has a covector independent of the ket projection. Calibrate
therefore at the reference projection even when the vacuum at the
desired projection vanishes. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n k : Type}
variable [LinearOrder k] [Fintype k]

lemma anti_add (X Y Z : FC k) : antiB (X+Y) Z = antiB X Z + antiB Y Z := by
  unfold antiB
  rw [add_mul,mul_add]
  abel

lemma mixed_row (J : Op k) (i j : k) :
    antiB (takeF i) (coupleRow J j) = J j i • (1 : FC k) := by
  rw [coupleRow,antiB_sum']
  simp_rw [antiB_smul',antiB,mixed]
  simp [apply_ite _ _]

lemma row_put (J : Op k) (i j : k) : antiB (coupleRow J i) (put j) = 0 := by
  rw [coupleRow,antiB_sum]
  simp_rw [antiB_smul,antiB,put_put]
  simp

/-- Components of the raw gluino field in the paired Fock basis. -/
def raw (J : Op k) (i : k) := takeF i + coupleRow J i

lemma raw_put (J : Op k) (i j : k) :
    antiB (raw J i) (put j) = if i = j then 1 else 0 := by
  rw [raw,anti_add,row_put,add_zero]
  exact mixed i j

theorem raw_anti (J : Op k) (g : Jᵀ = -J) (i j : k) :
    antiB (raw J i) (raw J j) = 0 := by
  have h : antiB (coupleRow J j) (coupleRow J i) = 0 := by
    conv => lhs; rhs; unfold coupleRow
    rw [antiB_sum']
    simp_rw [antiB_smul',row_put,smul_zero,Finset.sum_const_zero]
  have e : J j i = -J i j := congrFun (congrFun g i) j
  rw [raw,anti_add,raw,antiB_comm _ (takeF i),anti_add,
    show antiB (takeF j) (takeF i) = 0 from take_take j i,zero_add,
    antiB_comm (takeF i),mixed_row,antiB_comm _ (coupleRow J i),anti_add,
    h,add_zero,mixed_row,e,neg_smul,neg_add_cancel]

def rawLinear (J : Op k) : (k → ℂ) →ₗ[ℂ] FC k where
  toFun x := ∑ i, x i • raw J i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem raw_sq (J : Op k) (g : Jᵀ = -J) (x : k → ℂ) :
    rawLinear J x * rawLinear J x = 0 := by
  have h : antiB (rawLinear J x) (rawLinear J x) = 0 := by
    change antiB (∑ i, x i • raw J i) (∑ i, x i • raw J i) = 0
    rw [antiB_sum]
    simp_rw [antiB_sum',antiB_smul,antiB_smul',raw_anti J g]
    simp
  ext i j
  exact add_self_eq_zero.mp (Matrix.ext_iff.mpr h i j)

/-- Ordered evaluation, with multiplication in operator order. -/
def rawField (J : Op k) (g : Jᵀ = -J) : Grass k →ₐ[ℂ] FC k :=
  ExteriorAlgebra.lift ℂ ⟨rawLinear J,raw_sq J g⟩

theorem raw_gen (J : Op k) (g : Jᵀ = -J) (i : k) :
    rawField J g (gen i) = raw J i := by
  rw [rawField,gen,ExteriorAlgebra.lift_ι_apply]
  simp [rawLinear,Pi.single_apply,ite_smul]

theorem raw_deriv (J : Op k) (g : Jᵀ = -J) (i : k) (A : Grass k) :
    rawField J g (deriv i A) = rawField J g A * put i -
      put i * rawField J g (subst (-1 : Op k) A) := by
  induction A using grass_induction with
  | one => simp [deriv_one]
  | add x y a b =>
    simp only [map_add,a,b,add_mul,mul_add]
    abel
  | smul c x a =>
    simp only [map_smul,a,smul_mul_assoc,mul_smul_comm,smul_sub]
  | mul x j a =>
    have e : subst (-1 : Op k) (gen j) = -gen j := by
      rw [subst_gen]; simp [Matrix.one_apply]
    have b : rawField J g (if i = j then x else 0) =
        rawField J g x * antiB (raw J j) (put i) := by
      rw [raw_put]
      by_cases h : i = j
      · simp [h]
      simp [h,Ne.symm h]
    rw [deriv_gen,map_sub,b,map_mul,map_mul,map_mul,map_mul,e,map_neg,a,raw_gen]
    unfold antiB
    rw [mul_add,sub_mul,mul_neg,mul_neg]
    simp only [mul_assoc]
    abel

theorem raw_swap (J : Op k) (g : Jᵀ = -J) (i : k) (A : Grass k) :
    rawField J g A * raw J i = raw J i * rawField J g (subst (-1 : Op k) A) := by
  rw [← raw_gen J g,← map_mul,swap_involute,map_mul]

/-- The bra is the first argument. -/
def matrixElement (q p : Wave k) : FC k →ₗ[ℂ] ℂ where
  toFun X := inner ℂ q (acts X p)
  map_add' X Y := by rw [act_add,inner_add_right]
  map_smul' c X := by rw [act_smul,inner_smul_right]; rfl

theorem line_fixed {P : Op k} (p : IsStarProjection P) (J : Op k) :
    acts (lineOp P) (filled P J) = filled P J := by
  rw [filled,← act_mul,(line_proj p).1.eq]

omit [LinearOrder k] in
lemma row_vec (A : Op k) (f : FC k →ₗ[ℂ] ℂ) (X : FN k) (i : k) :
    (Aᵀ *ᵥ fun j => f (X j)) i = f (prong X A i) := by
  simp only [mulVec,dotProduct,transpose_apply,prong,map_sum,map_smul,smul_eq_mul]

lemma ket_rows {P : Op k} (p : IsStarProjection P) (J : Op k) (i : k) :
    acts (prong put P i) (filled P J) = 0 ∧
    acts (prong takeF (cc (1-P)) i) (filled P J) = 0 := by
  rw [prong_p,prong_t]
  constructor
  · apply tarp p (line_fixed p J)
    rw [← act_mul,p.1.eq]
  apply tars p (line_fixed p J)
  rw [← act_mul,mul_sub,mul_one,p.1.eq,sub_self,act_zero]

theorem right_rows {P : Op k} (p : IsStarProjection P) (J : Op k)
    (f : FC k →ₗ[ℂ] ℂ) (u : ∀ Y, acts Y (filled P J) = 0 → f Y = 0) :
    Pᵀ *ᵥ (fun i => f (put i)) = 0 ∧
      (1-P) *ᵥ (fun i => f (takeF i)) = 0 := by
  constructor
  · funext i
    rw [row_vec]
    exact u _ (ket_rows p J i).1
  funext i
  have t := row_vec (cc (1-P)) f takeF i
  rw [ccT,p.one_sub.isSelfAdjoint] at t
  rw [t]
  exact u _ (ket_rows p J i).2

theorem left_rows {Q : Op k} (q : IsStarProjection Q) (J : Op k)
    (f : FC k →ₗ[ℂ] ℂ) (u : ∀ Y, acts (star Y) (filled Q J) = 0 → f Y = 0) :
    (1-Q)ᵀ *ᵥ (fun i => f (put i)) = 0 ∧
      Q *ᵥ (fun i => f (takeF i)) = 0 := by
  constructor
  · funext i
    rw [row_vec]
    apply u
    rw [prong_p]
    change acts (remove _) _ = _
    rw [← prong_t]
    exact (ket_rows q J i).2
  funext i
  have t := row_vec (cc Q) f takeF i
  rw [ccT,q.isSelfAdjoint] at t
  rw [t]
  apply u
  rw [prong_t,remove,star_star,← prong_p]
  exact (ket_rows q J i).1

/-- Separate the creation component using a projection on the one-particle space. -/
theorem creation_part (J P : Op k) (w : J * J = -1) (a : P * J = J * Pᵀ)
    (f : FC k →ₗ[ℂ] ℂ)
    (c : (1-P)ᵀ *ᵥ (fun i => f (put i)) = 0)
    (t : P *ᵥ (fun i => f (takeF i)) = 0) :
    (fun i => f (put i)) = -(J * P) *ᵥ (fun i => f (raw J i)) := by
  have h : (fun i => f (raw J i)) =
      (fun i => f (takeF i)) + J *ᵥ (fun i => f (put i)) := by
    funext i
    simp only [raw,map_add,coupleRow,map_sum,map_smul,Pi.add_apply,mulVec,dotProduct,smul_eq_mul]
  rw [transpose_sub,transpose_one,sub_mulVec,one_mulVec,sub_eq_zero] at c
  rw [h,neg_mulVec,← mulVec_mulVec,mulVec_add,t,zero_add,mulVec_mulVec _ P J,a,
    ← mulVec_mulVec,← c,mulVec_mulVec,w,neg_mulVec,one_mulVec,neg_neg]

/-- The right derivative of the matrix element is another insertion.
The two projectors need not commute, or even have equal ranks. -/
theorem fock_recursion (J P Q : Op k) (g : Jᵀ = -J) (w : J * J = -1)
    (p : IsStarProjection P) (q : IsStarProjection Q)
    (a : P * J = J * Pᵀ) (b : Q * J = J * Qᵀ) (i : k) (A : Grass k) :
    let f := (matrixElement (filled Q J) (filled P J)).comp (rawField J g).toLinearMap
    f (deriv i A) = f (A * ∑ j, (J * (P+Q-1)) i j • gen j) := by
  let φ := matrixElement (filled Q J) (filled P J)
  let r := φ.comp (LinearMap.mul ℂ (FC k) (rawField J g A))
  let l := φ.comp ((LinearMap.mul ℂ (FC k)).flip (rawField J g (subst (-1 : Op k) A)))
  have s : (fun j => l (raw J j)) = (fun j => r (raw J j)) := by
    funext j
    exact congrArg φ (raw_swap J g j A).symm
  have d := right_rows p J r (by
    intro Y u
    change inner ℂ _ (acts (_ * Y) _) = 0
    rw [act_mul,u,map_zero,inner_zero_right])
  have e := left_rows q J l (by
    intro Y u
    change inner ℂ _ (acts (Y * _) _) = 0
    rw [act_mul,← act_inner,u,inner_zero_left])
  have t : (1-P) * J = J * (1-P)ᵀ := by
    rw [sub_mul,one_mul,transpose_sub,transpose_one,mul_sub,mul_one,a]
  have y := creation_part J (1-P) w t r (by rw [sub_sub_cancel]; exact d.1) d.2
  have z := creation_part J Q w b l e.1 e.2
  rw [s] at z
  have u : (fun j => r (put j)) - (fun j => l (put j)) =
      (J * (P+Q-1)) *ᵥ (fun j => r (raw J j)) := by
    rw [y,z,← sub_mulVec]
    congr 1
    rw [mul_sub,mul_one,mul_sub,mul_one,mul_add]
    abel
  change φ (rawField J g (deriv i A)) = φ (rawField J g _)
  rw [raw_deriv,map_sub,map_mul (rawField J g),map_sum (rawField J g)]
  simp_rw [map_smul,raw_gen]
  change r (put i) - l (put i) = r (∑ j, (J * (P+Q-1)) i j • raw J j)
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  exact congrFun u i

theorem adjoint_row (J : Op k) (w : J * J = -1) (h : ∀ i j, star (J i j) = J i j) (i : k) :
    ∑ j, J i j • star (raw J j) = coupleRow J i - takeF i := by
  simp only [raw,coupleRow,star_add,takeF,star_star,star_sum,star_smul,h,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (f:=fun j l => (J i j * J j l) • star (put l))]
  simp_rw [← Finset.sum_smul,← Matrix.mul_apply,w]
  simp [Matrix.one_apply,sub_eq_add_neg]

/-- The top product of the raw operators has a fixed covector.
This determines the phase without inverting a vacuum coefficient. -/
theorem top_bra (J : Op k) (g : Jᵀ = -J) (w : J * J = -1)
    (h : ∀ i j, star (J i j) = J i j) (X : FC k) (u : ∀ i, X * raw J i = 0)
    (q : Wave k) :
    acts (star X) q = (acts (star X) q).ofLp ∅ • pairWave J := by
  apply pair_only g
  intro i
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← act_sub,← act_mul,← adjoint_row J w h,Finset.sum_mul]
  simp_rw [smul_mul_assoc,← star_mul,u,star_zero,smul_zero,Finset.sum_const_zero,act_zero]

theorem pair_inner (J P : Op k) (g : Jᵀ = -J) (w : J * star J = 1)
    (p : IsStarProjection P) (a : P * J = J * Pᵀ) :
    inner ℂ (pairWave J) (filled P J) = 1 := by
  have e : inner ℂ (filled P J) (filled P J) = 1 := by
    rw [inner_self_eq_norm_sq_to_K,pair_norm _ _ p a w g]
    simp
  nth_rw 1 [← line_fixed p J]
  rw [← act_inner,(line_proj p).isSelfAdjoint.star_eq]
  exact e

theorem independent_top (J P Q : Op k) (g : Jᵀ = -J) (w : J * J = -1)
    (h : ∀ i j, star (J i j) = J i j)
    (p : IsStarProjection P) (q : IsStarProjection Q)
    (a : P * J = J * Pᵀ) (b : Q * J = J * Qᵀ)
    (X : FC k) (u : ∀ i, X * raw J i = 0) (v : Wave k) :
    inner ℂ v (acts X (filled P J)) = inner ℂ v (acts X (filled Q J)) := by
  have z : star J = -J := by
    rw [← g]
    ext i j
    rw [Matrix.star_apply,transpose_apply,h]
  have t : J * star J = 1 := by rw [z,mul_neg,w,neg_neg]
  rw [← act_inner,← act_inner,top_bra J g w h X u v,inner_smul_left,inner_smul_left,
    pair_inner J P g t p a,pair_inner J Q g t q b]

variable [Fintype n] [DecidableEq n]

theorem top_right (J : Op k) (g : Jᵀ = -J)
    (R : Matrix n k ℂ) (S : Matrix k n ℂ) (e : S * R = 1) (i : k) :
    rawField J g (subst R top) * raw J i = 0 := by
  have z (j : n) : top * gen j = 0 := word_kill
    (List.mem_ofFn.mpr ((Fintype.equivFin n).symm.surjective j))
  have v : top * subst S (gen i) = 0 := by
    rw [subst_gen,Finset.mul_sum]
    simp_rw [mul_smul_comm,z,smul_zero,Finset.sum_const_zero]
  have u := congrArg (subst R) v
  rw [map_mul,subst_comp,e,subst_one,map_zero] at u
  rw [← raw_gen J g,← map_mul,u,map_zero]

/-- The reference pair fixes the normalization of every ordered polynomial.
Neither the form nor its vacuum coefficient has to be invertible. -/
theorem ordered_pair (J P Q : Op k) (g : Jᵀ = -J) (w : J * J = -1)
    (h : ∀ i j, star (J i j) = J i j)
    (p : IsStarProjection P) (q : IsStarProjection Q)
    (a : P * J = J * Pᵀ) (b : Q * J = J * Qᵀ)
    (R : Matrix n k ℂ) (S : Matrix k n ℂ) (e : R * S = 1) (d : S * R = 1)
    (M C : Op n) (m : Mᵀ = -M) (c : Cᵀ = -C)
    (u : Sᵀ * (J * (P+Q-1)) = M * R) (v : Sᵀ * (J * (Q+Q-1)) = C * R)
    (A : Grass n) :
    inner ℂ (filled Q J) (acts (rawField J g (subst R A)) (filled P J)) *
      berezinOn (gaussianOn C) = berezinOn (gaussianOn M * A) := by
  let f (L : Op k) := (matrixElement (filled Q J) (filled L J)).comp (rawField J g).toLinearMap
  let F (L : Op k) := (f L).comp (subst R).toLinearMap
  have y := source_recursion M m (F P)
    (source_change R S e M _ u (f P) (fock_recursion J P Q g w p q a b)) A
  have z := source_recursion C c (F Q)
    (source_change R S e C _ v (f Q) (fock_recursion J Q Q g w q q b b)) 1
  have t : F P top = F Q top :=
    independent_top J P Q g w h p q a b _ (top_right J g R S d) _
  have one : F Q 1 = 1 := by
    change inner ℂ (filled Q J) (acts (rawField J g (subst R 1)) (filled Q J)) = 1
    have r : star J = -J := by
      rw [← g]
      ext i j
      rw [Matrix.star_apply,transpose_apply,h]
    rw [map_one,map_one,act_one,inner_self_eq_norm_sq_to_K,
      pair_norm Q J q b (by rw [r,mul_neg,w,neg_neg]) g]
    simp
  rw [one,mul_one] at z
  change F P A * _ = _
  rw [y,t,mul_right_comm,← z,one_mul]

end
end Paper.Occupied
