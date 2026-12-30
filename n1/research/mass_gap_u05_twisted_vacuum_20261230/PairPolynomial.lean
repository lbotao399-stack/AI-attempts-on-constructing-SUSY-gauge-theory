import TwistedVacuum.PairFactor

/-! No positivity or sign choice for the real coefficient is needed. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]
variable {I : Type}
variable {ω : A →L[ℂ] ℂ} {u v : I → A}
variable [IsScalarTower ℝ ℂ A]

theorem PairedState.polynomial (h : PairedState ω u v) (l : List I) (hl : l.Nodup) (m : ℝ) :
    ω (exponential (m • (l.map u).sum) * exponential (l.map v).sum) =
      (1 + (m : ℂ)) ^ l.length := by
  induction l with
  | nil => simp [exponential,Algebra.smul_def,NormedSpace.exp_zero,h.normalized]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hd : ∀ j ∈ l, i ≠ j := fun j hj e => hi (e ▸ hj)
    have huu := (commute_list (v := u) (fun j hj => h.uu i j (hd j hj))).1
    have huv := (commute_list (v := v) (fun j hj => h.uv i j (hd j hj))).1
    have hvv := (commute_list (v := v) (fun j hj => h.vv i j (hd j hj))).1
    have hvu := (commute_list (v := u)
      (fun j hj => (h.uv j i (hd j hj).symm).symm)).1
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have hm : ∀ x y : A, m • (x+y) = m • x + m • y := by
      intro x y
      simp only [Algebra.smul_def,mul_add]
    rw [add_comm (u i),hm,pair_sum_exp ((huu.symm.smul_left m).smul_right m),
      pair_sum_exp hvv,h.factor i m (exponential (m • (l.map u).sum))
      (exponential (l.map v).sum) ((hvu.symm.smul_left m).exp_left ℝ) (huv.exp_right ℝ)
      (hvv.exp_right ℝ),ih hn,pow_succ']

#print axioms TwistedVacuum.PairedState.polynomial

end TwistedVacuum
end
