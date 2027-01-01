import TargetBareClover.Restriction

/-! Simultaneous on-site comparison of any row of forward labels with any row of centered labels. Both use the very same fine field. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion
variable {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2))
  (u v : Field → ℂ)

def joint : Grassmann n :=
  (∑ l, u l • latticeField x U l) - bareField x U (reference v)

theorem lattice_flip (i j α : Fin 4) :
    latticeField x U (.strength j i α) = - latticeField x U (.strength i j α) := by
  simp only [latticeField,← literal_colour,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [face_swap,signal_inv,neg_smul]

theorem raw_zero {z : Field → ℂ} (h : symmetric z) :
    (∑ l, z l • latticeField x U l) = 0 := by
  refine cancel_total exchange _ ?_
  intro l
  cases l with
  | bilinear b =>
    change z (.bilinear b) • _ = -(z (.bilinear b) • _)
    simp only [h.1 b,zero_smul,neg_zero]
  | strength i j α =>
    change z (.strength j i α) • latticeField x U (.strength j i α) =
      -(z (.strength i j α) • latticeField x U (.strength i j α))
    rw [h.2 j i α,lattice_flip x U i j,smul_neg]

theorem raw_basis :
    (∑ l, u l • latticeField x U l) =
    ∑ l : Index, reduce u l • latticeField x U l.val := by
  have h := raw_zero x U (remainder u)
  simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] at h
  rw [h]
  simp only [expand,Finset.sum_apply,Pi.smul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i.val]
  · simp [unit]
  · intro j hj
    simp [unit,hj]

theorem joint_basis :
    joint x U u v =
      ∑ l : Index, (reduce u l • latticeField x U l.val -
        reduce v l • bareField x U (centered l.val)) := by
  rw [joint,raw_basis,via_basis,Finset.sum_sub_distrib]
  simp only [site_evaluation,map_sum,map_smul]

theorem back_lattice (l : Field) :
    back x (latticeField x U l) = evaluate (seenLinks x U) (forward l) := by
  cases l with
  | bilinear b => rw [← exact_bilinear]; exact back_center x U (.bilinear b)
  | strength i j α =>
    simp only [latticeField,map_sum,map_smul,back_letter,forward,read_rooted,literal_colour,as_psi]

theorem joint_read (L : Gluinos →ₗ[ℂ] ℂ) :
    L (back x (joint x U u v)) =
      ∑ l : Index, (reduce u l * L (evaluate (seenLinks x U) (forward l.val)) -
        reduce v l * L (evaluate (seenLinks x U) (centered l.val))) := by
  simp only [joint_basis,map_sum,map_sub,map_smul,back_center,back_lattice,smul_eq_mul]

end
end TargetBareClover

#print axioms TargetBareClover.joint
#print axioms TargetBareClover.lattice_flip
#print axioms TargetBareClover.raw_zero
#print axioms TargetBareClover.raw_basis
#print axioms TargetBareClover.joint_basis
#print axioms TargetBareClover.back_lattice
#print axioms TargetBareClover.joint_read
