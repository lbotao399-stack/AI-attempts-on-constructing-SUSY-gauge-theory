import LoPlane
import LoTranslate

/-!
# Changing from a turn about the origin to a turn about a positive time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {s c a : ℝ}

theorem time_nonnegative (p : 0 < c) (s : ℝ) : 0 ≤ ((c:ℂ) - phase s * c).re := by
  rw [Complex.sub_re,Complex.ofReal_re,sub_nonneg]
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p])

theorem start (m : Motions P) (f : Functional P K) (i : Positive P w) (p : 0 < c) :
    Recenter T K (P.val w) (P.val (circle P w c 0)) := by
  rw [circle,m.turn_zero]
  exact translate m f i (by simpa using p.le)

theorem displacement (m : Motions P) (f : Functional P K) (p : 0 < c)
    (h : Positive P (P.turn s (circle P w c a))) :
    Recenter T K (P.val (P.turn s (circle P w c a))) (P.val (circle P w c (a+s))) := by
  have e : P.shift ((c:ℂ) - phase s * c) (P.turn s (circle P w c a)) =
      circle P w c (a+s) := by
    rw [circle,m.interchange,m.shift_add,sub_add_cancel,m.turn_add,add_comm s a,circle]
  rw [← e]
  exact translate m f h (time_nonnegative p s)

theorem circle_period (m : Motions P) (w : W) (c t : ℝ) :
    circle P w c (t+2*Real.pi) = P.turn (2*Real.pi) (circle P w c t) := by
  rw [circle,circle,m.interchange,phase_period,one_mul,m.turn_add,add_comm t]

theorem odd_period (m : Motions P) (i : Positive P (circle P w c 0)) (o : P.odd w = true) :
    P.val (circle P w c (2*Real.pi)) = -P.val (circle P w c 0) := by
  have z := circle_period m w c 0
  rw [zero_add] at z
  rw [z,m.spin _ i]
  simp only [circle,m.parity,m.turn_zero,o,if_true]

#print axioms LorentzRaw.time_nonnegative
#print axioms LorentzRaw.start
#print axioms LorentzRaw.displacement
#print axioms LorentzRaw.circle_period
#print axioms LorentzRaw.odd_period
end LorentzRaw
