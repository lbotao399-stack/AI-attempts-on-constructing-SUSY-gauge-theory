import PositiveMass.Operations
import OrderedMass.Threshold

/-! Countably many bounds cover all finite sets of labels. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap OrderedMass
variable {n B : ℕ} {V : Label}

def hull (n B : ℕ) (V : Label) : Prop :=
  ∀ L : Label →ₗ[ℂ] ℂ, ‖L V‖ ≤ (B : ℝ) * ∑ W ∈ basisSet n, ‖L W‖

theorem hull_mono {B' : ℕ} (hh : hull n B V) (hb : B ≤ B') : hull n B' V :=
  fun L => (hh L).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem hull_of_mem (hv : V ∈ Label.dim n) : ∃ B : ℕ, hull n B V := by
  rw [← basis_span] at hv
  induction hv using Submodule.span_induction with
  | mem V hv =>
    refine ⟨1,fun L => ?_⟩
    rw [Nat.cast_one,one_mul]
    exact Finset.single_le_sum (f := fun W => ‖L W‖) (fun _ _ => norm_nonneg _) hv
  | zero => exact ⟨0,by simp [hull]⟩
  | add V W _ _ hi hj =>
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hj
    refine ⟨a+b,fun L => ?_⟩
    rw [map_add,Nat.cast_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha L) (hb L))
  | smul c V _ hi =>
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := exists_nat_gt ‖c‖
    refine ⟨b*a,fun L => ?_⟩
    rw [map_smul,norm_smul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul hb.le (ha L) (norm_nonneg _) (Nat.cast_nonneg _)

theorem finite_labels (A : Finset Label) :
    ∃ n B : ℕ, ∀ V ∈ A, hull n B V := by
  classical
  choose j hj using label_exists_dim
  let n := A.sup j
  have hd : ∀ V ∈ A, V ∈ Label.dim n :=
    fun V hv => labelDim_mono (Finset.le_sup (f := j) hv) (hj V)
  choose! b hb using fun V hv => hull_of_mem (hd V hv)
  exact ⟨n,A.sup b,fun V hv => hull_mono (hb V hv) (Finset.le_sup hv)⟩

#print axioms PositiveMass.hull
#print axioms PositiveMass.hull_mono
#print axioms PositiveMass.hull_of_mem
#print axioms PositiveMass.finite_labels

end PositiveMass
end
