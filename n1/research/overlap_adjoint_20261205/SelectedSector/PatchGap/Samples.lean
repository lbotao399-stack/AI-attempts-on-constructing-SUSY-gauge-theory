import PatchGap.Attain
import PatchGap.Velocity

/-! Independent patch-site and connector labels are retained until the physical paths are substituted. The two frames are evaluated once for the whole bond. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]
variable {T I : Type} [Fintype T] [Fintype I]

structure Bond (S T I : Type) [Fintype I] where
  r : S
  s : T
  left : I → S
  right : I → T
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

abbrev Input (S T I : Type) := Pairs S × Pairs T × (I → Mat2)

variable (b : Bond S T I)

def Bond.sample (p : Input S T I) (i : I) :=
  wrap (frame b.r p.1 (b.left i)) (frame b.s p.2.1 (b.right i)) (1 + p.2.2 i)

def Bond.mean (p : Input S T I) := ∑ i, b.w i • b.sample p i

theorem Bond.mean_origin : b.mean 0 = 1 := by
  simp only [mean,sample,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,frame_origin,Pi.one_apply,
    wrap,fund_one,star_one,add_zero,mul_one,← Finset.sum_smul,b.total,one_smul]

theorem Bond.mean_real {p : Input S T I} (h : ∀ i, ∃ g : SU2, 1 + p.2.2 i = fundamental g) :
    realQuaternion (b.mean p) := by
  apply quaternion_sum
  intro i
  obtain ⟨g,k⟩ := h i
  rw [sample,k]
  exact quaternion (frame b.r p.1 (b.left i) * g * (frame b.s p.2.1 (b.right i))⁻¹)

theorem Bond.weighted_loss (p : Input S T I) (g : SU2) :
    loss (b.mean p) g =
      ∑ i, b.w i * (1-scalar (b.sample p i * star (fundamental g))) := by
  simp only [loss,mean,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
    mul_sub,mul_one,Finset.sum_sub_distrib,b.total]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Bond
#print axioms XuGap.PatchGap.Input
#print axioms XuGap.PatchGap.Bond.sample
#print axioms XuGap.PatchGap.Bond.mean
#print axioms XuGap.PatchGap.Bond.mean_origin
#print axioms XuGap.PatchGap.Bond.mean_real
#print axioms XuGap.PatchGap.Bond.weighted_loss
