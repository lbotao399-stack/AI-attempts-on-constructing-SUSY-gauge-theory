import SectorFourth.Centers

/-! Along the common time line the reflected pair has the conjugate entry. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

theorem temporal (c d : ℂ) (u : ℝ) :
    entry c d u 0 = c / (u:ℂ)^3 := by
  simp only [entry,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  by_cases h : (u:ℂ) = 0
  · simp [h]
  · field_simp; ring

theorem time_flip (p u v : Bool) :
    timeEntry (!p) u v = -timeEntry p u v := by
  cases p <;> cases u <;> cases v <;> simp [timeEntry]

theorem axis_real (a b : Leg) : conj (axis a b) = axis a b := by
  simp [axis,sign,apply_ite (conj : ℂ → ℂ)]

abbrev possible (a b : Leg) := a.colour = b.colour ∧ plus a.site ≠ plus b.site


theorem on_axis (a b : Leg) (h : ¬(a.moved || b.moved)) :
    axis a b = if possible a b then
      timeEntry (plus a.site) a.down b.down / ((a.site.val:ℂ) - b.site.val)^3 else 0 := by
  rw [axis,if_neg h]
  unfold possible timeEntry sign
  by_cases hs : a.down = b.down <;> simp [hs,and_assoc]

theorem right_active (n : ℕ) (a b : Leg) (h : ¬(a.moved || b.moved)) :
    free (centre n) (.inr a) (.inr b) = axis a b := by
  rw [on_axis a b h]
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
  simp [free,possible,chir,leg,vertex,centre_diff,orient,spatial,point,offset,speed,
    h.1,h.2,restrict_plane,temporal]

theorem left_active (n : ℕ) (a b : Leg) (h : ¬(a.moved || b.moved)) :
    free (centre n) (.inl a) (.inl b) = conj (axis a b) := by
  rw [axis_real,on_axis a b h]
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
  simp [free,possible,chir,leg,vertex,centre_diff,orient,spatial,point,offset,speed,
    h.1,h.2,restrict_plane,temporal,time_flip]
  rw [show -(a.site.val:ℂ) + b.site.val = -((a.site.val:ℂ) - b.site.val) by ring]
  rw [(show Odd 3 by decide).neg_pow,neg_div_neg_eq]

#print axioms SectorFourth.temporal
#print axioms SectorFourth.time_flip
#print axioms SectorFourth.axis_real
#print axioms SectorFourth.possible
#print axioms SectorFourth.on_axis
#print axioms SectorFourth.right_active
#print axioms SectorFourth.left_active

end SectorFourth
end
