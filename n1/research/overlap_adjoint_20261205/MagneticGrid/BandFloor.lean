import EightRead
import NinthDirection

/-!
# Both trial-complement bounds without either reconstruction hypothesis
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 505000
set_option maxRecDepth 4000

open Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Site Op)
variable {n k : ℕ} [NeZero n] {M : Op n} {B η : ℝ}

def timeForOrbit (n : ℕ) : Prop := 32 ≤ n ∧ orbitDelay ≤ n

theorem orbit_time : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → timeForOrbit n := by
  obtain ⟨l,hl⟩ := exists_nat_gt orbitDelay
  exact ⟨32+l,fun n h => ⟨by omega,hl.le.trans (Nat.cast_le.mpr (by omega))⟩⟩

def nearWord (M : Op n) (k : ℕ) (B : ℝ) : Prop :=
  ∀ u, ‖bandDirac M u - word k (seam (reference 0 n)) (asSite u)‖ ≤ B*‖u‖

theorem word_margin (a : (n:ℝ)*B ≤ 1/1024) :
    2*(1/(6*(n:ℝ))) + B ≤ (n:ℝ)⁻¹/2 := by
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hn,mul_le_mul_of_nonneg_right a hn.le]

theorem transported_kernel (late : timeForOrbit n) (e : Even n)
    (cost : (n:ℝ)*B ≤ 1/1024) (a : nearWord M k B) :
    ∃ K : Submodule ℂ (Fields n), finrank ℂ Kᗮ ≤ 8 ∧
      ∀ u ∈ K, 2*(1/(6*(n:ℝ)))*‖u‖ ≤ ‖bandDirac M u‖ := by
  obtain ⟨K,s,q⟩ := full_kernel late.1 e late.2 k
  refine ⟨K,s,?_⟩
  intro u hu
  have r := norm_le_norm_add_norm_sub (bandDirac M u) (word k (seam (reference 0 n)) (asSite u))
  linarith only [r,q u hu,a u,mul_le_mul_of_nonneg_right (word_margin cost) (norm_nonneg u)]

theorem complement_both (late : timeForOrbit n) (e : Even n) (cost : (n:ℝ)*B ≤ 1/1024) (a : nearWord M k B)
    (six : finrank ℂ (trialPlus n)=6) (two : finrank ℂ (trialMinus n)=2)
    (hη : 0 ≤ η) (sep : 2*η < 1/(6*(n:ℝ)))
    (lp : ∀ u ∈ trialPlus n, ‖onFields M u‖ ≤ η*‖u‖)
    (lm : ∀ u ∈ trialMinus n, ‖u-onFields M u‖ ≤ η*‖u‖) :
    (∀ u ∈ (trialPlus n)ᗮ ⊓ physicalPlus n, ‖u‖ ≤ 6*(n:ℝ)*‖onFields M u‖) ∧
    (∀ u ∈ (trialMinus n)ᗮ ⊓ (physicalPlus n)ᗮ, ‖u‖ ≤ 6*(n:ℝ)*‖u-onFields M u‖) := by
  obtain ⟨K,size,high⟩ := transported_kernel late e cost a
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hs : η ≤ 1/(6*(n:ℝ)) := by linarith
  have ortho : trialMinus n ≤ (trialPlus n)ᗮ :=
    (trial_minus n).trans (Submodule.orthogonal_le (trial_plus n))
  have lowP : ∀ u ∈ trialPlus n, ‖bandDirac M u‖ ≤ 1/(6*(n:ℝ))*‖u‖ := by
    intro u hu
    rw [band_plus _ _ (trial_plus _ hu)]
    exact (lp u hu).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have lowM : ∀ u ∈ trialMinus n, ‖bandDirac M u‖ ≤ 1/(6*(n:ℝ))*‖u‖ := by
    intro u hu
    rw [band_minus _ _ (trial_minus _ hu)]
    exact (lm u hu).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  have step (u : Fields n) (p : u ∈ (trialPlus n)ᗮ) (m : u ∈ (trialMinus n)ᗮ) :
      ‖u‖ ≤ 6*(n:ℝ)*‖bandDirac M u‖ := by
    have r := ninth_direction _ _ K ortho six two size (by positivity : 0 < 1/(6*(n:ℝ))) lowP lowM high u p m
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < 6*(n:ℝ)),mul_comm ‖bandDirac M u‖] at r
    exact r
  constructor
  · intro u hu
    rw [←band_plus _ _ hu.2]
    apply step _ hu.1
    exact (trialMinus n).mem_orthogonal' u |>.mpr fun v hv =>
      ((physicalPlus n).mem_orthogonal _).mp (trial_minus n hv) u hu.2
  · intro u hu
    rw [←band_minus _ _ hu.2]
    exact step _ (Submodule.orthogonal_le (trial_plus n) hu.2) hu.1

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.orbit_time
#print axioms XuGap.MagneticGrid.word_margin
#print axioms XuGap.MagneticGrid.transported_kernel
#print axioms XuGap.MagneticGrid.complement_both
