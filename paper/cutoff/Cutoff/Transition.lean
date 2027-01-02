import Cutoff.Exterior
import Cutoff.Pairing

/-! # The two projected parts of the ordered derivative -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {Q P C : Op n} (q : IsStarProjection Q) (p : IsStarProjection P)
    (d : Q * C = C * Qᵀ) (e : P * C = C * Pᵀ) (g : Cᵀ = -C)
    (L : FC n →ₗ[ℂ] ℂ)

include p e in
lemma split_right (b : ∀ A, L (A * lineOp P) = L A) :
    P *ᵥ (fun i => L (exteriorAction g (gen i))) = (fun i => L (takeF i)) ∧
    (1-P) *ᵥ (fun i => L (exteriorAction g (gen i))) = (fun i => L (coupleRow C i)) := by
  have k : (fun i => L (exteriorAction g (gen i))) =
      (fun i => L (takeF i)) + (fun i => L (coupleRow C i)) := by
    funext i
    rw [exterior_gen,map_add]
    rfl
  rw [k,sub_mulVec,one_mulVec,mulVec_add,band_right p L b,band_right_zero p e L b,
    add_zero,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

lemma pass_take (x : Grass n) :
    (fun i => L (exteriorAction g x * takeF i)) =
    (-C) *ᵥ (fun j => L (exteriorAction g (deriv j x))) +
    (fun i => L (takeF i * exteriorAction g (subst (-1 : Op n) x))) := by
  funext i
  rw [pass_operator g _ (fun j => -C i j) (exterior_take g i)]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,Pi.add_apply,mulVec,dotProduct]
  rfl

lemma pass_put (x : Grass n) :
    (fun i => L (exteriorAction g x * coupleRow C i)) =
    C *ᵥ (fun j => L (exteriorAction g (deriv j x))) +
    (fun i => L (coupleRow C i * exteriorAction g (subst (-1 : Op n) x))) := by
  funext i
  rw [pass_operator g _ (C i) (exterior_put g i)]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,Pi.add_apply,mulVec,dotProduct]

include q p d e in
theorem source_equation (b : ∀ A, L (A * lineOp P) = L A) (a : ∀ A, L (lineOp Q * A) = L A)
    (x : Grass n) :
    overlapPair Q P *ᵥ (fun j => L (exteriorAction g (x * gen j))) =
      ((1-Q)-Q) *ᵥ (C *ᵥ (fun j => L (exteriorAction g (deriv j x)))) := by
  have k := split_right p e g (L.comp (LinearMap.mulLeft ℂ (exteriorAction g x)))
    (fun A => by simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,← mul_assoc,b])
  let y := exteriorAction g (subst (-1 : Op n) x)
  let φ := L.comp (LinearMap.mulRight ℂ y)
  have t : ∀ A, φ (lineOp Q * A) = φ A := by
    intro A
    simp only [φ,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc,a]
  have v := band_left_zero q φ t
  have w := band_left q d φ t
  simp only [φ,y,LinearMap.comp_apply,LinearMap.mulRight_apply] at v w
  simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,← map_mul] at k
  rw [overlapPair,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,k.1,k.2,pass_take,pass_put,
    mulVec_add,mulVec_add,v,sub_mulVec (1:Op n) Q (fun i => L (coupleRow C i * _)),
    one_mulVec,w,sub_self,add_zero,add_zero,neg_mulVec,mulVec_neg]
  simp only [sub_mulVec,one_mulVec]
  abel

end Paper.CutComparison
end

/-! ## The finite Schwinger–Dyson equations for any two occupied states -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]

def matrixElement (q p : Wave n) : FC n →ₗ[ℂ] ℂ where
  toFun A := inner ℂ q (acts A p)
  map_add' _ _ := by rw [act_add,inner_add_right]
  map_smul' c A := by rw [act_smul,inner_smul_right]; rfl

def transition {C : Op n} (g : Cᵀ = -C) (q p : Wave n) : Grass n →ₗ[ℂ] ℂ :=
  (matrixElement q p).comp (exteriorAction g).toLinearMap

variable {Q P C : Op n} (q : IsStarProjection Q) (p : IsStarProjection P)
    (d : Q * C = C * Qᵀ) (e : P * C = C * Pᵀ) (u : C ∈ unitary (Op n)) (g : Cᵀ = -C)

include q in
lemma chirality_twice : ((1-Q)-Q) * ((1-Q)-Q) = 1 := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    show Q * Q = Q from q.isIdempotentElem]
  abel

include q p d e u in
theorem transition_deriv {v w : Wave n} (hv : Sea Q v) (hw : Sea P w)
    (i : n) (x : Grass n) :
    transition g v w (deriv i x) =
      ∑ j, (star C * ((1-Q)-Q) * overlapPair Q P) i j * transition g v w (x * gen j) := by
  let L := matrixElement v w
  have h : ∀ A, L (A * lineOp P) = L A := by
    intro A
    change inner ℂ v (acts (A * lineOp P) w) = _
    rw [act_mul,hw.1]
    rfl
  have k : ∀ A, L (lineOp Q * A) = L A := by
    intro A
    change inner ℂ v (acts (lineOp Q * A) w) = _
    rw [act_mul,← act_inner,(line_proj q).isSelfAdjoint,hv.1]
    rfl
  change _ = ((star C * ((1-Q)-Q) * overlapPair Q P) *ᵥ
    (fun j => L (exteriorAction g (x * gen j)))) i
  rw [← mulVec_mulVec,source_equation q p d e g L h k,← mulVec_mulVec,
    mulVec_mulVec _ ((1-Q)-Q) ((1-Q)-Q),chirality_twice q,one_mulVec,mulVec_mulVec,
    u.1,one_mulVec]
  rfl

end Paper.CutComparison
end

/-! ## The product of all generators reads the fixed paired state -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {C : Op n} (u : C ∈ unitary (Op n)) (g : Cᵀ = -C)

include u
lemma rotated_adjoint (i : n) :
    ∑ j, C i j • star (exteriorAction g (gen j)) = coupleRow C i - takeF i := by
  have b (k j : n) : star (C j k) = -(star C) j k := by
    have e : C j k = -C k j := congrFun (congrFun g k) j
    rw [Matrix.star_apply,e,star_neg]
  simp only [exterior_gen,star_add,coupleRow,star_sum,star_smul,smul_add,
    sum_add_distrib,takeF,star_star]
  have d (k : n) : (∑ j, C i j * star (C j k)) = -(1:Op n) i k := by
    simp only [b,mul_neg,sum_neg_distrib]
    change -(C * star C) i k = _
    rw [u.2]
  rw [show (∑ j, C i j • ∑ k, star (C j k) • star (put k)) = -star (put i) by
        simp only [Finset.smul_sum,smul_smul]
        rw [sum_comm]
        simp only [← sum_smul,d]
        simp [Matrix.one_apply,ite_smul],sub_eq_add_neg]

lemma top_state (v : Wave n) :
    ∃ c : ℂ, acts (star (exteriorAction g Paper.top)) v = c • pairWave C := by
  let y := acts (star (exteriorAction g Paper.top)) v
  refine ⟨y.ofLp ∅,pair_only g ?_⟩
  intro i
  have h (j : n) : acts (star (exteriorAction g (gen j))) y = 0 := by
    have z : (Paper.top : Grass n) * gen j = 0 := word_kill (mem_top j)
    dsimp only [y]
    rw [← act_mul,← star_mul,← map_mul,z,map_zero,star_zero,act_zero]
  have k : acts (coupleRow C i - takeF i) y = 0 := by
    rw [← rotated_adjoint u g i,act_sum]
    simp only [act_smul,h,smul_zero,sum_const_zero]
  rw [act_sub,sub_eq_zero] at k
  exact k.symm

end Paper.CutComparison
end

/-! ## The top coefficient is identical in every rank sector -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {Q P C : Op n} (q : IsStarProjection Q) (p : IsStarProjection P)
    (d : Q * C = C * Qᵀ) (e : P * C = C * Pᵀ) (u : C ∈ unitary (Op n)) (g : Cᵀ = -C)

include p in
lemma paired_inner (h : Sea P (filled P C)) :
    inner ℂ (pairWave C) (filled P C) = 1 := by
  have a : inner ℂ (filled P C) (filled P C) = 1 := by
    rw [inner_self_eq_norm_sq_to_K,h.2]
    simp
  rw [← h.1,← act_inner,(line_proj p).isSelfAdjoint]
  exact a

include q p d e u in
lemma top_constant (v : Wave n) :
    transition g v (filled P C) Paper.top = transition g v (filled Q C) Paper.top := by
  obtain ⟨c,a⟩ := top_state u g v
  change inner ℂ v (acts (exteriorAction g Paper.top) (filled P C)) = inner ℂ v (acts (exteriorAction g Paper.top) (filled Q C))
  rw [← act_inner,← act_inner,a,inner_smul_left,inner_smul_left,
    paired_inner p (paired_sea p e u g),paired_inner q (paired_sea q d u g)]

include q p d e u in
theorem top_on_source {l : Type*} [Fintype l] [DecidableEq l]
    (R : Matrix l n ℂ) (W : Matrix n l ℂ) (b : W * R = 1) (v : Wave n) :
    transition g v (filled P C) (subst R Paper.top) =
      transition g v (filled Q C) (subst R Paper.top) := by
  rw [subst_top R W b,map_smul,map_smul,top_constant q p d e u g]

include q in
lemma same_overlap : overlapPair Q Q = 1 := by
  simp only [overlapPair,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    show Q * Q = Q from q.isIdempotentElem]
  abel

end Paper.CutComparison
end

/-! ## A Pfaffian identity with an arbitrary exterior insertion, including singular overlap -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {l : Type*} [Fintype l] [DecidableEq l]
variable {Q P C : Op n} (q : IsStarProjection Q) (p : IsStarProjection P)
    (d : Q * C = C * Qᵀ) (e : P * C = C * Pᵀ) (u : C ∈ unitary (Op n)) (g : Cᵀ = -C)
    (R : Matrix l n ℂ) (W : Matrix n l ℂ) (a : R * W = 1) (b : W * R = 1)
    {K : Matrix l l ℂ} (s : Wᵀ * (star C * ((1-Q)-Q)) * W = K) (k : Kᵀ = -K)
include q d u a b s k

lemma top_reference :
    berezinOn (gaussianOn K) *
      transition g (filled Q C) (filled Q C) (subst R Paper.top) = 1 := by
  have v := paired_sea q d u g
  have h := change_gaussian R W a b _ (transition_deriv q q d d u g v v)
    (by rw [same_overlap q,Matrix.mul_one,s]) k 1
  rw [map_one,mul_one] at h
  rw [← h]
  change inner ℂ (filled Q C) (acts (exteriorAction g 1) (filled Q C)) = 1
  rw [map_one,act_one,inner_self_eq_norm_sq_to_K,v.2]
  simp

include p e in
theorem all_sources {D : Matrix l l ℂ} (o : overlapPair Q P * W = W * D)
    (z : (K * D)ᵀ = -(K * D)) (x : Grass l) :
    berezinOn (gaussianOn (K * D) * x) =
      transition g (filled Q C) (filled P C) (subst R x) * berezinOn (gaussianOn K) := by
  have v := paired_sea q d u g
  have w := paired_sea p e u g
  have m : Wᵀ * (star C * ((1-Q)-Q) * overlapPair Q P) * W = K * D := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,o,← Matrix.mul_assoc,← Matrix.mul_assoc,s]
  rw [change_gaussian R W a b _ (transition_deriv q p d e u g v w) m z,
    top_on_source q p d e u g R W b,mul_assoc,mul_comm _ (berezinOn _),
    top_reference q d u g R W a b s k,mul_one]

end Paper.CutComparison
end
