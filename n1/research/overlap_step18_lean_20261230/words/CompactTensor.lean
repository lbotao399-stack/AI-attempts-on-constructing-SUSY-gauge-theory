import CompactCore

/-! Constructing the actual reflected joint product on the compact core, without
postulating `JointTensor`. This supplies the finite-period/finite-family domain.
The all-Schwartz tensor/approximation extension is intentionally separate. -/
open scoped SchwartzMap Topology ContDiff
namespace Step18.Canonical
noncomputable section

def splitLinear (k l : ℕ) : Configuration (k+l) ≃ₗ[ℝ] Configuration k × Configuration l where
  toFun x := (fun j => x (Fin.castAdd l j), fun j => x (Fin.natAdd k j))
  invFun p := Fin.append p.1 p.2
  left_inv := by
    intro x
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;> simp
  right_inv := by intro p; ext j <;> simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def splitCLE (k l : ℕ) : Configuration (k+l) ≃L[ℝ] Configuration k × Configuration l :=
  (splitLinear k l).toContinuousLinearEquiv

/-- Actual joint product on Cartesian configuration spaces has compact support. -/
theorem compact_product_support {k l : ℕ} (f : JointTest k) (g : JointTest l)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun x : Configuration k × Configuration l => f x.1 * g x.2) := by
  apply (hf.isCompact.prod hg.isCompact).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  constructor
  · exact tsupport_comp_subset_preimage f continuous_fst (tsupport_mul_subset_left hx)
  · exact tsupport_comp_subset_preimage g continuous_snd (tsupport_mul_subset_right hx)

/-- Actual concatenated tensor test with all contact positions retained. -/
def compactTensor {k l : ℕ} (f : JointTest k) (g : JointTest l)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) : JointTest (k+l) :=
  ((compact_product_support f g hf hg).comp_homeomorph (splitCLE k l).toHomeomorph).toSchwartzMap
    (by
      change ContDiff ℝ ∞ (fun x : Configuration (k+l) =>
        f (fun j => x (Fin.castAdd l j)) * g (fun j => x (Fin.natAdd k j)))
      exact (f.smooth'.comp (by fun_prop)).mul (g.smooth'.comp (by fun_prop)))

@[simp] theorem compactTensor_apply {k l : ℕ} (f : JointTest k) (g : JointTest l)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (x : Configuration (k+l)) :
    compactTensor f g hf hg x =
      f (fun j => x (Fin.castAdd l j)) * g (fun j => x (Fin.natAdd k j)) := rfl

theorem compactTensor_hasCompactSupport {k l : ℕ} (f : JointTest k) (g : JointTest l)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (compactTensor f g hf hg) :=
  (compact_product_support f g hf hg).comp_homeomorph (splitCLE k l).toHomeomorph

def reverseReflectHomeomorph (k : ℕ) (axis : Fin 4) (u : ℝ) :
    Configuration k ≃ₜ Configuration k where
  toFun := reverseReflect axis u
  invFun := reverseReflect axis u
  left_inv := reverseReflect_involutive axis u
  right_inv := reverseReflect_involutive axis u
  continuous_toFun := reverseReflect_continuous k axis u
  continuous_invFun := reverseReflect_continuous k axis u

theorem reflectedTest_hasCompactSupport {k : ℕ} (axis : Fin 4) (u : ℝ)
    (f : JointTest k) (hf : HasCompactSupport f) :
    HasCompactSupport (reflectedTest axis u f) := by
  have h := (hf.comp_homeomorph (reverseReflectHomeomorph k axis u)).comp_left (g := star) (by simp)
  convert h using 1
  funext x
  exact reflectedTest_apply axis u f x

/-- Concrete physical Gram on compact half words. Unlike `halfGram`, it needs
no analytic tensor supplier. It still needs the actual physical label matrix
and canonical distribution, and does not postulate their positivity. -/
def compactSourceGram (S : Hierarchy) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (w v : CompactHalfWord axis u) : ℂ :=
  ∑ m : Fin w.val.val.length → Paper.Field,
    reflectionCoeff R axis w.val.val m *
      S (w.val.val.length+v.val.val.length) (Fin.append m v.val.val.labels)
        (compactTensor (reflectedTest axis u w.val.val.test) v.val.val.test
          (reflectedTest_hasCompactSupport axis u _ w.property) v.property)

/-- Agreement with the all-Schwartz source interface is proved, not assumed:
pointwise uniqueness of the product fixes the restriction. -/
theorem compactSourceGram_eq (S : Hierarchy) (P : JointTensor) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (w v : CompactHalfWord axis u) :
    compactSourceGram S R axis u w v = halfGram S P R axis u w.val v.val := by
  unfold compactSourceGram halfGram sourceGram
  apply Finset.sum_congr rfl
  intro m hm
  congr 2
  ext x
  exact (P.tensor_apply _ _ x).symm

@[simp] theorem compactTensor_empty_empty (hf hg : HasCompactSupport emptyTest) :
    compactTensor emptyTest emptyTest hf hg = emptyTest := by
  ext x
  rw [compactTensor_apply]
  simp

@[simp] theorem compactSourceGram_empty (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) :
    compactSourceGram S R axis u (emptyCompactHalfWord axis u) (emptyCompactHalfWord axis u) =
      S 0 Fin.elim0 emptyTest := by
  have he : (default : Fin 0 → Paper.Field) = Fin.elim0 := Subsingleton.elim _ _
  simp [compactSourceGram, reflectionCoeff, emptyCompactHalfWord, emptyHalfWord,
    emptyWord, he]
  congr 2

theorem compactSourceGram_vacuum (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (h : S 0 Fin.elim0 emptyTest = 1) :
    compactSourceGram S R axis u (emptyCompactHalfWord axis u) (emptyCompactHalfWord axis u) = 1 := by
  simpa using h


#print axioms compact_product_support
#print axioms compactTensor_hasCompactSupport
#print axioms reflectedTest_hasCompactSupport
#print axioms compactSourceGram_eq
end
end Step18.Canonical
