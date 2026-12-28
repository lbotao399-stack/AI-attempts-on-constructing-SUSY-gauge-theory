import XuGap.SlabWaves
import XuGap.UnitBlocks

/-!
# The actual windows of length two

Zero is included only for the first window. The clock has unit width
after division by twice the physical scale, even in the presence of atoms.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

variable {E : ℝ}

def screen (E : ℝ) (j : ℕ) : H →L[ℂ] H :=
  S.cut (E*((j+2 : ℕ) : ℝ)) - (if j = 0 then 0 else S.cut (E*j))

def clock (E : ℝ) (j : ℕ) : H →L[ℂ] H :=
  (↑((2*E)⁻¹) : ℂ) • S.read (slabMoment (E*j) (E*((j+2 : ℕ) : ℝ)))

theorem screen_bound (E : ℝ) (j : ℕ) : ‖screen S E j‖ ≤ 1 := by
  unfold screen
  split
  · rw [sub_zero]
    exact (S.cut_band _).contraction
  · exact S.slab_norm _ _

theorem clock_unit (hE : 0 < E) (j : ℕ) : UnitInterval (clock S E j) ((j:ℝ)/2) := by
  let a := E*(j:ℝ)
  let b := E*((j+2:ℕ):ℝ)
  have h : BoundedSymbol (fun _ => (1 : ℂ)) := ⟨measurable_const,1,fun _ => norm_one.le⟩
  have h₁ := (slabMoment_bounded a b).scale (↑((2*E)⁻¹) : ℂ)
  unfold UnitInterval clock
  rw [← S.scale _ (slabMoment_bounded _ _),← S.one,← S.scale _ h,← S.sub h₁ (h.scale _)]
  apply S.cost (h₁.diff (h.scale _))
  intro p
  change ‖_ * (slabMoment a b p) - _ * 1‖ ≤ _
  rw [mul_one,slabMoment,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_le]
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a ≤ b := by unfold a b; gcongr; omega
  have hx : max a (firstMoment b p) ≤ b :=
    max_le hab ((firstMoment_le b p).trans_eq (max_eq_left hb))
  have hy := le_max_left a (firstMoment b p)
  unfold a b at *
  push_cast at *
  constructor
  · rw [le_sub_iff_add_le,le_inv_mul_iff₀ (by positivity)]
    linarith
  · rw [sub_le_iff_le_add,inv_mul_le_iff₀ (by positivity)]
    linarith

theorem screen_moment (hE : 0 < E) (j : ℕ) :
    S.read (slabMoment (E*j) (E*((j+2 : ℕ) : ℝ))) * screen S E j =
    screen S E j * S.HP (E*((j+2 : ℕ) : ℝ)) := by
  by_cases hj : j = 0
  · subst j
    let b := E*((0+2 : ℕ) : ℝ)
    have hv : slabMoment (E*(↑(0:ℕ):ℝ)) b = fun p => (firstMoment b p : ℂ) := by
      funext p
      rw [slabMoment,Nat.cast_zero,mul_zero,max_eq_right (firstMoment_nonneg _ _)]
    rw [hv, screen,if_pos rfl,sub_zero]
    unfold JointSpectrum.HP JointSpectrum.cut
    rw [← S.mul (firstMoment_bounded _) (energySymbol_bounded _),
      ← S.mul (energySymbol_bounded _) (firstMoment_bounded _)]
    congr 1
    funext p
    exact mul_comm _ _
  rw [screen,if_neg hj]
  exact S.slab_generator (by gcongr; omega)

#print axioms XuGap.NativeSchwartz.screen
#print axioms XuGap.NativeSchwartz.clock
#print axioms XuGap.NativeSchwartz.screen_bound
#print axioms XuGap.NativeSchwartz.clock_unit
#print axioms XuGap.NativeSchwartz.screen_moment
end XuGap.NativeSchwartz
