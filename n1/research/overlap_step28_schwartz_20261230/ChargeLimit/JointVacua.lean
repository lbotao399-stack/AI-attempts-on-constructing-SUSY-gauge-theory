import ChargeLimit.EvenMatrices
import ChargeLimit.JointBasis

/-! Simultaneous eigenvectors for the entire family of compressed
compact polynomials, including the nonsymmetric ones. -/
noncomputable section
open Paper Complex
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical

structure Observable (T : QuantumTheory) where
  A : Op T
  D : Op T
  z : ℂ
  left : LocalPoly A
  right : LocalPoly D
  adj : Adj A D

variable {T : QuantumTheory} (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]

def symmetric (p : Observable T) : Module.End ℂ (Fixed W) :=
  p.z • compress W p.A + star p.z • compress W p.D

lemma isSymmetric (p : Observable T) : (symmetric W p).IsSymmetric := by
  intro x y
  simp only [symmetric,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,compress_adj W p.left p.right p.adj,
    compress_adj W p.right p.left p.adj.symm,Complex.star_def,Complex.conj_conj]
  exact add_comm _ _

lemma symmetric_commute (p q : Observable T) : Commute (symmetric W p) (symmetric W q) := by
  have h {A : Op T} (ha : LocalPoly A) : Commute (compress W A) (symmetric W q) :=
    Commute.add_right ((compressed_commute W ha q.left).smul_right _)
      ((compressed_commute W ha q.right).smul_right _)
  exact Commute.add_left ((h p.left).smul_left _) ((h p.right).smul_left _)

def Eigen (x : Fixed W) : Prop := ∀ A, LocalPoly A → ∃ z : ℂ, compress W A x = z • x

lemma eigen (x : Fixed W) (h : ∀ p : Observable T, ∃ z : ℂ, symmetric W p x = z • x) :
    Eigen W x := by
  intro A ha
  obtain ⟨D,hd,he⟩ := ha.adjoint (kinBase W)
  obtain ⟨a,h₁⟩ := h ⟨A,D,1,ha,hd,he⟩
  obtain ⟨b,h₂⟩ := h ⟨A,D,I,ha,hd,he⟩
  simp only [symmetric,LinearMap.add_apply,LinearMap.smul_apply,star_one,one_smul,
    Complex.star_def,conj_I] at h₁ h₂
  refine ⟨(a-I*b)/2,?_⟩
  have hf : I • (I • compress W A x + (-I) • compress W D x) = I • b • x := congrArg (I • ·) h₂
  rw [smul_add,smul_smul,smul_smul,I_mul_I,mul_neg,I_mul_I,neg_neg,one_smul,
    neg_one_smul,smul_smul] at hf
  rw [div_eq_inv_mul,mul_smul,sub_smul,← h₁,← hf]
  module

abbrev Size := Fin (Module.finrank ℂ (Fixed W))

theorem diagonalize : ∃ e : OrthonormalBasis (Size W) ℂ (Fixed W), ∀ i, Eigen W (e i) := by
  obtain ⟨e,h⟩ := joint_basis (symmetric W) (isSymmetric W) (symmetric_commute W)
  exact ⟨e,fun i => eigen W (e i) (h i)⟩

end ChargeLimit.Vacua
