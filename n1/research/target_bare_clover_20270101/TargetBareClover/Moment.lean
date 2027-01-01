import TargetBareClover.Joint
import TargetBareClover.Scalar

/-! Each linear readout has a continuous coefficient and can be tested in the original normalized vacuum. Vanishing of its second moment forces local vanishing. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion Filter
open scoped Topology ComplexOrder
variable {n : ℕ+} (x : Lattice n)

theorem joint_cont (u v : Field → ℂ) (L : Gluinos →ₗ[ℂ] ℂ) :
    Continuous (fun U => L (back x (joint x U u v))) := by
  simp only [joint_read]
  apply continuous_finsetSum
  rintro ⟨l,hl⟩ _
  cases l with
  | bilinear b =>
    simp only [forward,centered,read_bilinear]
    exact continuous_const
  | strength i j α =>
    simp only [forward,centered,read_rooted,read_strength,map_sum,map_smul,smul_eq_mul]
    have a (r : Fin 3) (s t : Bool) :=
      (colour_cont r).comp (face_cont x i j s t)
    have b (r : Fin 3) : Continuous (fun U => clover (seenLinks x U) i j r) :=
      ((((a r true true).sub (a r true false)).sub (a r false true)).add
        (a r false false)).div_const _
    exact (continuous_const.mul (continuous_finsetSum _ fun r _ =>
      (a r true true).mul continuous_const)).sub (continuous_const.mul
        (continuous_finsetSum _ fun r _ => (b r).mul continuous_const))

def moment (β : ℝ) (c : SU2 → ℝ) (u v : Field → ℂ) (L : Gluinos →ₗ[ℂ] ℂ) : ℂ :=
  expectation (N:=n) β c (fun U => ((‖L (back x (joint x U u v))‖ ^ 2 : ℝ) : ℂ) •
    (1 : Grassmann n))

theorem moment_zero (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) {u v : Field → ℂ}
    (L : Gluinos →ₗ[ℂ] ℂ) (e : moment x β c u v L = 0) :
    ∀ᶠ U in 𝓝 (trivialField (n*2)), L (back x (joint x U u v)) = 0 := by
  by_contra nh
  apply ne_of_gt _ e
  apply normalized_positive β hc _ (joint_cont x u v L |>.norm.pow 2)
    (fun _ => sq_nonneg _)
  intro S hS
  by_contra! h
  apply nh
  filter_upwards [hS] with U hU
  by_contra h'
  exact (not_lt.mpr (h U hU)) (pow_pos (norm_pos_iff.mpr h') 2)

theorem vanish (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) {u v : Field → ℂ}
    (h : ∀ U, joint x U u v = 0) (L : Gluinos →ₗ[ℂ] ℂ) :
    moment x β c u v L = 0 := by
  rw [moment,normalized β hc]
  simp [functional,h]

end
end TargetBareClover

#print axioms TargetBareClover.joint_cont
#print axioms TargetBareClover.moment
#print axioms TargetBareClover.moment_zero
#print axioms TargetBareClover.vanish
