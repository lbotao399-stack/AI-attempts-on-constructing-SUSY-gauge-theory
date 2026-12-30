import VaEnd
import GoT.Lib.Point

/-!
# A Schwartz functional is fixed by its compactly supported values
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open GoT.Point

theorem detect (L : Test →ₗ[ℂ] ℂ) (s : Finset (ℕ × ℕ)) (C : ℝ)
    (b : ∀ f, ‖L f‖ ≤ C * sn s f) (z : ∀ f : Test, HasCompactSupport f → L f = 0)
    (g : Test) : L g = 0 := by
  obtain ⟨k,h⟩ := exists_shrinks 0
  have d (j : ℕ) : HasCompactSupport (k j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (h j).2.2
  have zero (j : ℕ) (x : E4) : L (tr x (k j)) = 0 :=
    z _ (OddLocal.compact_tr (k j) (d j) x)
  have eq (j : ℕ) : ∫ x, k j x * L (tr x g) = 0 := by
    rw [smear_functional L s C b,Band.conv_comm,← smear_functional L s C b]
    simp only [zero,mul_zero,integral_zero]
  have t := shrink_lim h (cont_tr L s C b g)
  have e : tr 0 g = g := by ext x; simp [tr]
  simp only [eq,e] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

def Controlled (L : Test →ₗ[ℂ] ℂ) : Prop :=
  ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f, ‖L f‖ ≤ C * sn s f

theorem sum_controlled {L M : Test →ₗ[ℂ] ℂ} (h : Controlled L) (k : Controlled M) :
    Controlled (L + M) := by
  obtain ⟨s,C,c,b⟩ := h
  obtain ⟨t,D,d,e⟩ := k
  refine ⟨s ∪ t,C + D,add_nonneg c d,?_⟩
  intro f
  rw [LinearMap.add_apply,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((b f).trans ?_) ((e f).trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) Finset.subset_union_left f) c
  · exact mul_le_mul_of_nonneg_left
      (Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) Finset.subset_union_right f) d

theorem controlled (b : SectorValue.EnergyBound T) (V : T.L) (w v : T.U.smooth) :
    Controlled (elt V w v) := by
  obtain ⟨N,r⟩ := b V
  obtain ⟨C,s,h⟩ := r 0
  refine ⟨s,‖(w : T.H)‖ * |C| * ‖(T.U.energy N v : T.H)‖,by positivity,fun f => ?_⟩
  have d := h f v
  rw [energy_zero,zero_add] at d
  rw [elt_apply]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _ ) |>.trans ?_)
  calc _ ≤ ‖(w : T.H)‖ * (|C| * sn s f * ‖(T.U.energy N v : T.H)‖) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _))
             (norm_nonneg _)) (norm_nonneg _)
       _ = _ := by ring

#print axioms ChiralValues.detect
#print axioms ChiralValues.Controlled
#print axioms ChiralValues.sum_controlled
#print axioms ChiralValues.controlled
end ChiralValues
