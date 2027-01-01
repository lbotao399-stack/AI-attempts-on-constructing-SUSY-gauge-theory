import ExactContacts.Radii

/-!
# Arbitrary physical profiles on the unit cell

Each point of the original open chart belongs to one of the
sixteen closed sheets. On the boundary a choice of sheet
suffices for positivity. The sampling formula uses all of them.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexOrder
namespace ExactContacts.Marked

def liftPosition (d : ℝ) (s : Sheet) (x : Fin 4 → ℝ) : E4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm fun i =>
    d * (x (i-1) - if s (i-1) then 1 else 0)

theorem liftPosition_apply (d : ℝ) (s : Sheet) (x : Fin 4 → ℝ) (i : Fin 4) :
    liftPosition d s x i = d * (x (i-1) - if s (i-1) then 1 else 0) := rfl

theorem continuous_position (d : ℝ) (s : Sheet) : Continuous (liftPosition d s) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    (continuous_pi fun _ => continuous_const.mul
      ((continuous_apply _).sub continuous_const))

theorem lifts_cover {d : ℝ} (p : 0 < d) {x : E4} (a : x ∈ cube d) :
    ∃ s : Sheet, ∃ t ∈ Set.Icc (0 : Fin 4 → ℝ) 1, liftPosition d s t = x := by
  let s : Sheet := fun i => decide (x (i+1) < 0)
  let t : Fin 4 → ℝ := fun i => x (i+1)/d + if s i then 1 else 0
  have b (i) : 0 ≤ t i ∧ t i ≤ 1 := by
    obtain ⟨u,v⟩ := abs_lt.mp (a (i+1))
    unfold t s
    simp only [decide_eq_true_eq]
    have lo : -1 < x (i+1) / d := (lt_div_iff₀ p).mpr (by linarith)
    have hi : x (i+1) / d < 1 := (div_lt_one p).mpr v
    split
    next h => exact ⟨by linarith,add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg h.le p.le)⟩
    next h => rw [add_zero]; exact ⟨div_nonneg (not_lt.mp h) p.le,hi.le⟩
  refine ⟨s,t,⟨fun i => (b i).1,fun i => (b i).2⟩,PiLp.ext fun i => ?_⟩
  rw [liftPosition_apply]
  unfold t
  rw [sub_add_cancel,add_sub_cancel_right]
  field_simp

variable {P : Programme} (X : Auxiliary P) (N : ℕ)

theorem copy_position (x : Site (X.size N)) (s : Sheet) :
    liftPosition X.d s (fraction x) = X.pos N (copySite x s) := by
  apply PiLp.ext
  intro i
  have u := chart_copy X N x s (i-1)
  rw [chart,sub_add_cancel] at u
  rw [liftPosition_apply]
  have k := X.d_pos
  field_simp at u
  split at u <;> simp_all [mul_comm]

end ExactContacts.Marked
