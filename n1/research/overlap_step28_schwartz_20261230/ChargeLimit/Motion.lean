import ChargeLimit.MotionLaw
import ChargeLimit.WordPairing

/-! Action on formal words before any quotient or completion. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.GNS
open Physical Physical.Frames Physical.CoreDomain

def basisMotion (a : X) (A : Spin) : Word → Formal
  | [] => ket []
  | (l,f)::w => ∑ j, covariance A l j • prepend j (push a A f) (basisMotion a A w)

def motion (a : X) (A : Spin) : End :=
  Finsupp.linearCombination ℂ (basisMotion a A)

@[simp] lemma motion_ket (a : X) (A : Spin) (w : Word) :
    motion a A (ket w) = basisMotion a A w := by
  unfold motion ket
  rw [Finsupp.linearCombination_single,one_smul]

lemma motion_prepend (a : X) (A : Spin) (l : Paper.Field) (f : Test) (v : Formal) :
    motion a A (prepend l f v) =
      ∑ j, covariance A l j • prepend j (push a A f) (motion a A v) := by
  induction v using atom_induction with
  | hz => simp
  | ha u v hu hv => simp only [map_add,hu,hv,smul_add,Finset.sum_add_distrib]
  | hs z w =>
    simp only [map_smul,prepend_ket,motion_ket,basisMotion,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma motion_one (v : Formal) : motion 0 1 v = v := by
  induction v using atom_induction with
  | hz => exact map_zero _
  | ha u v hu hv => rw [map_add,hu,hv]
  | hs z w =>
    rw [map_smul,motion_ket]
    apply congrArg
    induction w with
    | nil => rfl
    | cons e w ih =>
      rcases e with ⟨l,f⟩
      simp [basisMotion,ih,push_one,covariance_one,ite_smul]

lemma motion_mul (a b : X) (A B : Spin) (v : Formal) :
    motion (event a A b) (A*B) v = motion a A (motion b B v) := by
  induction v using atom_induction with
  | hz => simp
  | ha u v hu hv => rw [map_add,hu,hv,map_add,map_add]
  | hs z w =>
    rw [map_smul,map_smul,map_smul]
    apply congrArg
    induction w with
    | nil => simp [basisMotion]
    | cons e w ih =>
      rcases e with ⟨l,f⟩
      rw [← prepend_ket,motion_prepend,motion_prepend,ih,push_mul]
      simp only [map_sum,map_smul,motion_prepend,Finset.smul_sum,smul_smul,covariance_mul,
        Finset.sum_smul]
      rw [Finset.sum_comm]

lemma motion_onto (a : X) (A : Spin) : Function.Surjective (motion a A) := by
  intro v
  have hb : event a A (back a A) = 0 := by
    change a + L A (-L A⁻¹ a) = 0
    rw [map_neg,inverse',add_neg_cancel]
  exact ⟨motion (back a A) A⁻¹ v,by rw [← motion_mul,hb,mul_inv_cancel,motion_one]⟩

end ChargeLimit.GNS
