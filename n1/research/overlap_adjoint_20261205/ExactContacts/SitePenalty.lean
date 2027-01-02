import ExactContacts.SiteChord

/-!
# A bounded-mean local action for all paths from one origin
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature
attribute [local instance] Radial.linkProb

variable {x y : Site n} {m : ℕ}

def cube (x : Site n) (m : ℕ) : Finset (Site n) :=
  (region x m).image Prod.fst

theorem cube_card (x : Site n) (m : ℕ) : (cube x m).card ≤ capacity m :=
  Finset.card_image_le.trans (region_card x m)

theorem in_cube (h : Near k x y) (e : k ≤ m) : y ∈ cube x m :=
  Finset.mem_image.mpr ⟨(y,0),h.at_link e _,rfl⟩

theorem near_of_mem {j : Fin 4} (e : (y,j) ∈ region x m) : Near m x y := by
  simp only [region,Finset.mem_product,Finset.mem_univ,and_true] at e
  have a (i : Fin 4) : coord y i ∈ sides (coord x i) m := by
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
    exact e.2.2.2
  intro i
  obtain ⟨z,h,u⟩ := Finset.mem_image.mp (a i)
  exact ⟨z,(Finset.mem_Icc.mp h).1,(Finset.mem_Icc.mp h).2,u.symm⟩

theorem cube_near (h : y ∈ cube x m) : Near m x y := by
  obtain ⟨⟨y,j⟩,e,rfl⟩ := Finset.mem_image.mp h
  exact near_of_mem e

def penalty (β : ℝ) (x : Site n) (m : ℕ) (U : Config n) :=
  (β+1) * ∑ y ∈ cube x m, siteAction y U

theorem penalty_nonneg (g : 0 ≤ β) (x : Site n) (m : ℕ) (U : Config n) :
    0 ≤ penalty β x m U :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => site_nonneg _ _)

theorem penalty_cont (β : ℝ) (x : Site n) (m : ℕ) : Continuous (penalty β x m) :=
  continuous_const.mul (continuous_finset_sum _ fun y _ => site_cont y)

theorem penalty_agree (β : ℝ) {U V : Config n} (e : Agree (m+1) x U V) :
    penalty β x m U = penalty β x m V := by
  rw [penalty,penalty]
  exact congrArg ((β+1) * ·) (Finset.sum_congr rfl fun _ j => site_supported (cube_near j) le_rfl e)

theorem penalty_mean (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
      ∀ β : ℝ, 1 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ x : Site b.n,
      (∫ U, penalty β x m U * weight false β U ∂linkMeasure b.n) ≤ D * mass false b.n β := by
  obtain ⟨C,c,N,t⟩ := site_mean
  refine ⟨(capacity m:ℝ)*C,by unfold capacity; positivity,N,?_⟩
  intro b i β w k x
  simp_rw [penalty,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finset_sum,Finset.mul_sum]
  · refine (Finset.sum_le_card_nsmul _ _ (C * mass false b.n β) (fun y _ => t b i β w k y)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cube_card x m))
      (mul_nonneg c.le (positive b false (zero_le_one.trans w)).le)
  exact fun y _ => ((site_cont y).mul (weight_continuous b false β)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end ExactContacts.Fluctuation
