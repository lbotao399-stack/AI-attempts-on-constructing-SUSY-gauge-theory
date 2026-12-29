import XuGap.ActualU03TrajectoryPacket948
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Same actual fixed fit holomorphy from the uniform trial iterates
on the fixed physical reference displacement disk. -/
noncomputable section
namespace XuGap.ActualU03UniformFit948
open Set Filter Topology Metric
open scoped BigOperators
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03TrajectoryPacket948
variable {N:ℕ}

def iter (P:OriginalFit N) : ℕ→ℂ→Trial N
  | 0,_=>P.c
  | n+1,z=>phi P.c z P.delta (iter P n z)

def targetDisk (P:OriginalFit N):Set ℂ:= ball 0 (P.r 0/8)

def solved (P:OriginalFit N) (δ:ℂ):Trial N :=
  if h:‖δ‖≤P.r 0/8 then Classical.choose (actual_fit P δ h).exists else P.c

theorem solved_spec (P:OriginalFit N) (δ:ℂ) (h:‖δ‖≤P.r 0/8) :
    solved P δ∈box P.c P.R ∧ phi P.c δ P.delta (solved P δ)=solved P δ := by
  rw [solved,dif_pos h]
  exact Classical.choose_spec (actual_fit P δ h).exists

theorem iter_box (P:OriginalFit N) (δ:ℂ) (_h:‖δ‖≤P.r 0/8)
    (hself:MapsTo (phi P.c δ P.delta) (box P.c P.R) (box P.c P.R)) :
    ∀ n,iter P n δ∈box P.c P.R := by
  intro n
  induction n with
  | zero=>intro s; simpa [iter] using (P.pos s.val).le
  | succ n ih=>exact hself ih

theorem uniform_error (P:OriginalFit N) (δ:ℂ) (h:‖δ‖≤P.r 0/8)
    (hself:MapsTo (phi P.c δ P.delta) (box P.c P.R) (box P.c P.R))
    (hlip:∀ b∈box P.c P.R,∀ b'∈box P.c P.R,
      ‖phi P.c δ P.delta b-phi P.c δ P.delta b'‖≤(1/400:ℝ)*‖b-b'‖) :
    ∀ n,‖iter P n δ-solved P δ‖≤(1/400:ℝ)^n*P.r N := by
  obtain ⟨hb,hb'⟩:=solved_spec P δ h
  intro n
  induction n with
  | zero=>
    simp only [iter,pow_zero,one_mul]
    apply (pi_norm_le_iff_of_nonneg (P.pos N).le).mpr
    intro s
    rw [Pi.sub_apply,norm_sub_rev]
    exact (hb s).trans (P.mono _ _ (Nat.le_of_lt_succ s.isLt))
  | succ n ih=>
    have he := hlip (iter P n δ) (iter_box P δ h hself n) (solved P δ) hb
    rw [hb'] at he
    rw [iter]
    exact he.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

end XuGap.ActualU03UniformFit948
end
#print axioms XuGap.ActualU03UniformFit948.solved_spec
#print axioms XuGap.ActualU03UniformFit948.uniform_error
