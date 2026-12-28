import XuGap.GraphScale
import XuGap.GraphCutoff
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (D : Submodule ℂ H)

def actualDoubleDomain : Submodule ℂ (GraphSpace H) :=
  (D.prod D).comap (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toLinearMap

def actualDoublePair (x y : D) : actualDoubleDomain D :=
  ⟨graphPair (x:H) (y:H),⟨x.property,y.property⟩⟩

def actualDoubleFst (x : actualDoubleDomain D) : D :=
  ⟨(x:GraphSpace H).fst,x.property.1⟩

def actualDoubleSnd (x : actualDoubleDomain D) : D :=
  ⟨(x:GraphSpace H).snd,x.property.2⟩

theorem actualDoublePair_fst (x y : D) : actualDoubleFst D (actualDoublePair D x y) = x := rfl
theorem actualDoublePair_snd (x y : D) : actualDoubleSnd D (actualDoublePair D x y) = y := rfl
theorem actualDoublePair_eta (x : actualDoubleDomain D) :
    actualDoublePair D (actualDoubleFst D x) (actualDoubleSnd D x) = x := by
  apply Subtype.ext
  rfl

def actualDoubleDiag (N : Module.End ℂ D) : Module.End ℂ (actualDoubleDomain D) where
  toFun x := actualDoublePair D (N (actualDoubleFst D x)) (N (actualDoubleSnd D x))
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

def actualDoubleOff (A B : Module.End ℂ D) : Module.End ℂ (actualDoubleDomain D) where
  toFun x := actualDoublePair D (A (actualDoubleSnd D x)) (B (actualDoubleFst D x))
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

theorem actualDoubleDiag_pair (N : Module.End ℂ D) (x y : D) :
    actualDoubleDiag D N (actualDoublePair D x y) = actualDoublePair D (N x) (N y) := rfl

theorem actualDoubleOff_pair (A B : Module.End ℂ D) (x y : D) :
    actualDoubleOff D A B (actualDoublePair D x y) = actualDoublePair D (A y) (B x) := rfl

theorem actualDoubleOff_symmetric (A B : Module.End ℂ D)
    (h : ∀ x y : D, ⟪(A x:H),(y:H)⟫_ℂ = ⟪(x:H),(B y:H)⟫_ℂ) :
    ∀ x y : actualDoubleDomain D, ⟪actualDoubleOff D A B x,y⟫_ℂ =
      ⟪x,actualDoubleOff D A B y⟫_ℂ := by
  have hr (x y : D) : ⟪(B x:H),(y:H)⟫_ℂ = ⟪(x:H),(A y:H)⟫_ℂ := by
    have hh := congrArg (starRingEnd ℂ) (h y x)
    rw [inner_conj_symm,inner_conj_symm] at hh
    exact hh.symm
  intro x y
  change ⟪(actualDoubleOff D A B x:GraphSpace H),(y:GraphSpace H)⟫_ℂ =
    ⟪(x:GraphSpace H),(actualDoubleOff D A B y:GraphSpace H)⟫_ℂ
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change ⟪(A (actualDoubleSnd D x):H),(actualDoubleFst D y:H)⟫_ℂ+
    ⟪(B (actualDoubleFst D x):H),(actualDoubleSnd D y:H)⟫_ℂ =
    ⟪(actualDoubleFst D x:H),(A (actualDoubleSnd D y):H)⟫_ℂ+
    ⟪(actualDoubleSnd D x:H),(B (actualDoubleFst D y):H)⟫_ℂ
  rw [h,hr,add_comm]

theorem actualDoubleDiag_Core (N : Module.End ℂ D) (h : PowerCore N) :
    PowerCore (actualDoubleDiag D N) where
  dense := by
    let E := (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toHomeomorph
    have hd := h.dense.prod h.dense
    change Dense (E ⁻¹' ((D:Set H) ×ˢ (D:Set H)))
    rw [dense_iff_closure_eq,← E.preimage_closure,hd.closure_eq,preimage_univ]
  onto := by
    intro x
    obtain ⟨a,ha⟩ := h.onto (actualDoubleFst D x)
    obtain ⟨b,hb⟩ := h.onto (actualDoubleSnd D x)
    exact ⟨actualDoublePair D a b,by rw [actualDoubleDiag_pair,ha,hb,actualDoublePair_eta]⟩
  symmetric := by
    intro x y
    change ⟪(actualDoubleDiag D N x:GraphSpace H),(y:GraphSpace H)⟫_ℂ =
      ⟪(x:GraphSpace H),(actualDoubleDiag D N y:GraphSpace H)⟫_ℂ
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    change ⟪(N (actualDoubleFst D x):H),(actualDoubleFst D y:H)⟫_ℂ+
      ⟪(N (actualDoubleSnd D x):H),(actualDoubleSnd D y:H)⟫_ℂ =
      ⟪(actualDoubleFst D x:H),(N (actualDoubleFst D y):H)⟫_ℂ+
      ⟪(actualDoubleSnd D x:H),(N (actualDoubleSnd D y):H)⟫_ℂ
    exact congrArg₂ (·+·) (h.symmetric (actualDoubleFst D x) (actualDoubleFst D y))
      (h.symmetric (actualDoubleSnd D x) (actualDoubleSnd D y))
  grows := by
    intro x
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change ‖(x:GraphSpace H)‖^2 ≤ ‖(actualDoubleDiag D N x:GraphSpace H)‖^2
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.grows (actualDoubleFst D x)) _)
      (pow_le_pow_left₀ (norm_nonneg _) (h.grows (actualDoubleSnd D x)) _)

#print axioms XuGap.actualDoublePair_fst
#print axioms XuGap.actualDoublePair_snd
#print axioms XuGap.actualDoublePair_eta
#print axioms XuGap.actualDoubleDiag_pair
#print axioms XuGap.actualDoubleOff_pair
#print axioms XuGap.actualDoubleOff_symmetric
#print axioms XuGap.actualDoubleDiag_Core
end XuGap
