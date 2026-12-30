import MassGapBootstrap
import XuGap.EnergyDomain

/-!
# The common domain of rapid energy vectors

The band description is equivalent to finiteness of every polynomially
weighted square sum. Each unit band includes all multiplicities. No
restriction to the cyclic space of a distinguished field is made.
-/

noncomputable section

open Filter Topology Set

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure UnitResolution (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  band : ℕ → H →L[ℂ] H
  contract : ∀ j, ‖band j‖ ≤ 1
  diagonal : ∀ j k v, band j (band k v) = if j = k then band k v else 0
  exhaustive : ∀ v, Tendsto (fun n => ∑ j ∈ Finset.range n, band j v) atTop (𝓝 v)

variable (R : UnitResolution H)

def UnitResolution.Rapid (x : H) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, ∀ j : ℕ, (1+(j:ℝ))^p * ‖R.band j x‖ ≤ C

def UnitResolution.smooth : Submodule ℂ H where
  carrier := {x | R.Rapid x}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy p
    obtain ⟨A,ha⟩ := hx p
    obtain ⟨B,hb⟩ := hy p
    refine ⟨A+B,fun j => ?_⟩
    rw [map_add]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity :
      0 ≤ (1+(j:ℝ))^p)).trans (by rw [mul_add]; exact add_le_add (ha j) (hb j))
  smul_mem' := by
    intro c x hx p
    obtain ⟨A,ha⟩ := hx p
    refine ⟨‖c‖ * A,fun j => ?_⟩
    rw [map_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha j) (norm_nonneg c)

theorem UnitResolution.band_smooth (k : ℕ) (v : H) : R.band k v ∈ R.smooth := by
  intro p
  refine ⟨(1+(k:ℝ))^p * ‖R.band k v‖,fun j => ?_⟩
  rw [R.diagonal]
  split
  · subst j
    exact le_rfl
  · rw [norm_zero,mul_zero]
    positivity

theorem UnitResolution.dense : Dense (R.smooth : Set H) := by
  intro v
  exact mem_closure_of_tendsto (R.exhaustive v)
    (Eventually.of_forall fun n => R.smooth.sum_mem fun k _ => R.band_smooth k v)

def UnitResolution.pieces : EnergyPieces R.smooth H where
  piece j := (R.band j).toLinearMap.comp R.smooth.subtype
  sep := by
    intro u hu
    have hz : ∀ j, R.band j u = 0 := hu
    apply Subtype.ext
    have he := R.exhaustive u
    simp only [hz,Finset.sum_const_zero] at he
    exact tendsto_nhds_unique he tendsto_const_nhds
  rapid p u := by
    obtain ⟨C,hC⟩ := u.property p
    exact ⟨C,by rintro _ ⟨j,rfl⟩; exact hC j⟩

theorem UnitResolution.read_eq (n : ℕ) (x : R.smooth) :
    R.pieces.read n x = ∑ j ∈ Finset.range n, R.band j x := by
  rw [EnergyPieces.read,LinearMap.sum_apply]
  rfl

theorem UnitResolution.norm_bound (x : R.smooth) :
    ‖(x : H)‖ ≤ 2 * R.pieces.p 2 x := by
  apply le_of_tendsto (R.exhaustive x).norm
  exact Eventually.of_forall fun n => by
    rw [← R.read_eq n x]
    exact R.pieces.read_bound n x

def UnitResolution.slice (n : ℕ) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range n, R.band j

theorem UnitResolution.band_slice (n j : ℕ) (x : H) :
    R.band j (R.slice n x) = if j < n then R.band j x else 0 := by
  simp [UnitResolution.slice, sum_apply, map_sum, R.diagonal]

theorem UnitResolution.slice_smooth (n : ℕ) (x : H) : R.slice n x ∈ R.smooth := by
  rw [UnitResolution.slice,sum_apply]
  exact R.smooth.sum_mem fun j _ => R.band_smooth j x

def UnitResolution.input (n : ℕ) : EnergyInput R.pieces n where
  includeBand := (R.slice n).toLinearMap.codRestrict R.smooth (R.slice_smooth n)
  outside := by
    intro k hk v
    change R.band k (R.slice n v) = 0
    rw [R.band_slice,if_neg (not_lt_of_ge hk)]
  contract := by
    intro k v
    change ‖R.band k (R.slice n v)‖ ≤ ‖v‖
    rw [R.band_slice]
    split
    · simpa only [one_mul] using (R.band k).le_of_opNorm_le (R.contract k) v
    · simp

end XuGap
