import PhysicalSelection.PhysicalPair

/-! Chronologically ordered Euclidean points in the original spectral calculus.
The first position is relative to the observer, the second relative to the first. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3200000

def reflected_wave (h : ℝ) (x : Spatial) (p : FourMomentum) : ℂ :=
  originalWordHeatSymbol851 h p * translationWave (0,x) p

theorem reflected_wave_bounded {h : ℝ} (hh : 0 ≤ h) (x : Spatial) :
    BoundedSymbol (reflected_wave h x) :=
  (originalWordHeatBounded851 hh).product (translationWave_bounded _)

theorem reflected_wave_unit (h : ℝ) (x : Spatial) : reflected_wave h x 0 = 1 := by
  simp [reflected_wave,originalWordHeatSymbol851,translationWave,timePhase]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : JointSpectrum H)
    (M : OriginalU06HeatFamily851 J) {Ω : H}

theorem reflected_shift {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (x : Spatial) (v : H) :
    J.read (reflected_wave h x) (J.read (originalWordHeatSymbol851 s) v) =
      J.read (reflected_wave (h+s) x) v ∧
    J.read (originalWordHeatSymbol851 s) (J.read (reflected_wave h x) v) =
      J.read (reflected_wave (h+s) x) v := by
  have eq (p : FourMomentum) : reflected_wave h x p * originalWordHeatSymbol851 s p =
      reflected_wave (h+s) x p := by
    rw [reflected_wave,reflected_wave,mul_right_comm]
    simp only [originalWordHeatSymbol851,← Complex.ofReal_mul,← Real.exp_add,neg_add,add_mul]
  constructor
  · rw [← ContinuousLinearMap.mul_apply,← J.mul (reflected_wave_bounded hh _) (originalWordHeatBounded851 hs),
      show (fun p => reflected_wave h x p * originalWordHeatSymbol851 s p) =
        reflected_wave (h+s) x from funext eq]
  · rw [← ContinuousLinearMap.mul_apply,← J.mul (originalWordHeatBounded851 hs) (reflected_wave_bounded hh _),
      show (fun p => originalWordHeatSymbol851 s p * reflected_wave h x p) =
        reflected_wave (h+s) x from funext fun p => (mul_comm _ _).trans (eq p)]

def reflected_ordered (Ω : H) (h d : ℝ) (x y : Spatial) (r t : ℝ) : H :=
  J.read (reflected_wave (h-r) x) (M.matrix r
    (J.read (reflected_wave (d-r-t) y) (M.matrix t Ω)))

variable {J M} (ground : J.cut 0 Ω = Ω)
include ground in
theorem reflected_refine (h d : ℝ) (x y : Spatial) {r t u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hur : u ≤ r) (hvt : v ≤ t) (hr : r ≤ h) (ht : r+t ≤ d) :
    reflected_ordered J M Ω h d x y r t = reflected_ordered J M Ω h d x y u v := by
  have left := M.compatibility u (r-u) hu (sub_nonneg.mpr hur)
  have right := M.compatibility v (t-v) hv (sub_nonneg.mpr hvt)
  rw [add_sub_cancel] at left right
  have vac : J.read (originalWordHeatSymbol851 (t-v)) Ω = Ω := by
    rw [ground_symbol ground (originalWordHeatBounded851 (sub_nonneg.mpr hvt))]
    simp [originalWordHeatSymbol851]
  unfold reflected_ordered
  rw [left,right]
  simp only [ContinuousLinearMap.mul_apply,vac]
  rw [(reflected_shift J (sub_nonneg.mpr hr) (sub_nonneg.mpr hur) x _).1,
    (reflected_shift J (show 0 ≤ d-r-t by linarith) (sub_nonneg.mpr hur) y _).2,
    (reflected_shift J (show 0 ≤ d-r-t+(r-u) by linarith) (sub_nonneg.mpr hvt) y _).1,
    show h-r+(r-u) = h-u by ring,show d-r-t+(r-u)+(t-v) = d-u-v by ring]

include ground in
theorem reflected_order_independent (h d : ℝ) (x y : Spatial) {r t u v : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (rh : r ≤ h) (rt : r+t ≤ d) (uh : u ≤ h) (uv : u+v ≤ d) :
    reflected_ordered J M Ω h d x y r t = reflected_ordered J M Ω h d x y u v := by
  have hm := lt_min hr hu
  have hn := lt_min ht hv
  exact (reflected_refine ground h d x y hm hn (min_le_left _ _) (min_le_left _ _) rh rt).trans
    (reflected_refine ground h d x y hm hn (min_le_right _ _) (min_le_right _ _) uh uv).symm

/-- Use all the available time between the two fields. No equal-time product. -/
def reflected_pair (M : OriginalU06HeatFamily851 J) (Ω : H) (h d : ℝ) (x y : Spatial) : H :=
  reflected_ordered J M Ω h d x y (min h (d/2)) (d - min h (d/2))

theorem reflected_pair_read (M : OriginalU06HeatFamily851 J) (Ω : H)
    {h d : ℝ} (hh : 0 < h) (hd : 0 < d) (x y : Spatial) :
    ∃ (r t : ℝ) (_ : 0 < r) (_ : 0 < t) (a b : FourMomentum → ℂ),
      BoundedSymbol a ∧ BoundedSymbol b ∧ a 0 = 1 ∧ b 0 = 1 ∧
        reflected_pair M Ω h d x y = J.read b (M.matrix r (J.read a (M.matrix t Ω))) := by
  let r := min h (d/2)
  have hr : 0 < r := lt_min hh (half_pos hd)
  have ht : 0 < d-r := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hd))
  exact ⟨r,d-r,hr,ht,reflected_wave (d-r-(d-r)) y,reflected_wave (h-r) x,
    reflected_wave_bounded (sub_nonneg.mpr le_rfl) y,
    reflected_wave_bounded (sub_nonneg.mpr (min_le_left _ _)) x,
    reflected_wave_unit _ _,reflected_wave_unit _ _,rfl⟩

#print axioms XuGap.NativeSchwartz.reflected_wave
#print axioms XuGap.NativeSchwartz.reflected_wave_bounded
#print axioms XuGap.NativeSchwartz.reflected_wave_unit
#print axioms XuGap.NativeSchwartz.reflected_shift
#print axioms XuGap.NativeSchwartz.reflected_ordered
#print axioms XuGap.NativeSchwartz.reflected_refine
#print axioms XuGap.NativeSchwartz.reflected_order_independent
#print axioms XuGap.NativeSchwartz.reflected_pair
#print axioms XuGap.NativeSchwartz.reflected_pair_read
end XuGap.NativeSchwartz
