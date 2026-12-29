import XuGap.Sprint18OrbitLaw
import Mathlib.Tactic.Linarith

/-!
Failure test for an uncorrected representative seam. All edges are stored
in positive orientations. The threshold is independent of the root frame,
and applies to curved original input plaquettes below the fundamental cap.
-/

namespace XuGap.Sprint18

open MeasureTheory

variable {V : Type*} {E : V → V → Type*} {G : Type*} [Group G] {x y u z : V}
variable (D : Deck G) (s : V → Sheet) (U : Field E G)

/-- Changing the lift by one constant deck translation changes the
integer crossing exponent by a boundary term, even on repeated reads. -/
theorem translated_crossing (b : Sheet) (w : Walk E x y) :
    disp (crossing (fun v => b + s v)) w =
      disp (crossing s) w + b 0 * (s y 1 - s x 1) := by
  induction w with
  | nil => simp [disp]
  | edge e => simp only [disp, crossing, Pi.add_apply, Pi.sub_apply]; ring
  | rev p ih => rw [disp, ih, disp]; ring
  | join p q hp hq => rw [disp, hp, hq, disp]; ring

theorem closed_translation (b : Sheet) (w : Walk E x x) :
    disp (crossing (fun v => b + s v)) w = disp (crossing s) w := by
  simp [translated_crossing]

def square (a : E x y) (b : E y z) (c : E x u) (d : E u z) : Walk E x x :=
  .join (.join (.edge a) (.edge b)) (.rev (.join (.edge c) (.edge d)))

/-- The 12-square with the two seam crossings. Coordinates are zero-based. -/
theorem square_charge (a : E x y) (b : E y z) (c : E x u) (d : E u z)
    (ha : s y 0 = s x 0 + 1) (ha' : s y 1 = s x 1)
    (hb : s z 1 = s y 1 + 1) (hc : s u 1 = s x 1 + 1) :
    disp (crossing s) (square a b c d) = 1 := by
  simp only [square, disp, crossing, Pi.sub_apply, hb, ha', hc, ha]
  ring

variable (δ : Chord G)

theorem chord_symm (a b : G) : δ.d a b = δ.d b a := by
  rw [← δ.shift a b b⁻¹ a⁻¹]
  simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel, one_mul,
    inv_mul_cancel_left] using δ.inv b a

theorem chord_class (k v : G) : δ.d 1 (k * v * k⁻¹) = δ.d 1 v := by
  simpa using δ.shift 1 v k k⁻¹

/-- Every attempted root alignment pays at least the central chord
minus twice the actual curvature of this same closed word. -/
theorem seam_lower (w : Walk E x x) (k : G) :
    δ.d 1 (D.c ^ disp (crossing s) w) - 2 * δ.d 1 (word (cover D s U) w) ≤
      δ.d (word (seam D s U) w) (k * word (cover D s U) w * k⁻¹) := by
  let P := word (seam D s U) w
  let A := word (cover D s U) w
  let c := D.c ^ disp (crossing s) w
  have he : δ.d 1 (c * A) = δ.d 1 P := by
    have h := seam_word D s U w
    rw [word_gauge] at h
    unfold c A P
    rw [← h, chord_class]
  have hh : δ.d (c*A) c = δ.d 1 A := by
    rw [chord_symm]
    simpa using δ.shift 1 A c 1
  have h₁ := δ.triangle 1 (c*A) c
  rw [hh, he] at h₁
  have h₂ := δ.triangle 1 (k*A*k⁻¹) P
  rw [chord_class, chord_symm δ (k*A*k⁻¹) P] at h₂
  change δ.d 1 c - 2 * δ.d 1 A ≤ δ.d P (k * A * k⁻¹)
  linarith

theorem seam_obstructed (w : Walk E x x)
    (hcap : 2 * δ.d 1 (word (cover D s U) w) < δ.d 1 (D.c ^ disp (crossing s) w)) :
    ¬ ∃ h, seam D s U = gauge h (cover D s U) := by
  rintro ⟨h, he⟩
  have hw := seam_lower D s U δ w (h x)
  rw [he, word_gauge, δ.self] at hw
  exact (not_le.mpr (sub_pos.mpr hcap)) hw

/-- Sharper test for the fundamental SU(2) chord. Its squared distances
from I and -I add to four. Any common frame would force a traceless loop. -/
theorem fundamental_threshold (w : Walk E x x)
    (hcharge : disp (crossing s) w = 1)
    (hchord : ∀ a, (δ.d 1 a)^2 + (δ.d 1 (D.c * a))^2 = 4)
    (he : ∃ h, seam D s U = gauge h (cover D s U)) :
    (δ.d 1 (word (cover D s U) w))^2 = 2 := by
  obtain ⟨h, hp⟩ := he
  have hw := seam_word D s U w
  rw [word_gauge, hp, word_gauge, hcharge, zpow_one] at hw
  have hh := hchord (word (cover D s U) w)
  rw [← hw, chord_class, chord_class] at hh
  linarith

/-- An open fundamental cap, not just one flat input. This is a
counterexample to using uncorrected representative data for first-fit.
It says nothing about the actual output of a specific net. -/
theorem corner_laws [Fintype V] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [OpensMeasurableSpace (Key E → G)] (μ : Measure G) [IsProbabilityMeasure μ]
    (a : E x y) (b : E y z) (c : E x u) (d : E u z)
    (ha : s y 0 = s x 0 + 1) (ha' : s y 1 = s x 1)
    (hb : s z 1 = s y 1 + 1) (hc : s u 1 = s x 1 + 1)
    (hcap : 2 * δ.d 1 (word (cover D s U) (square a b c d)) < δ.d 1 D.c) :
    framedLaw μ (cover D s U) (Set.range (seen (cover D s U))) = 1 ∧
    framedLaw μ (seam D s U) (Set.range (seen (cover D s U))) = 0 := by
  apply separated_laws
  apply seam_obstructed D s U δ (square a b c d)
  rwa [square_charge s a b c d ha ha' hb hc, zpow_one]

end XuGap.Sprint18

#print axioms XuGap.Sprint18.translated_crossing
#print axioms XuGap.Sprint18.closed_translation
#print axioms XuGap.Sprint18.square_charge
#print axioms XuGap.Sprint18.chord_symm
#print axioms XuGap.Sprint18.chord_class
#print axioms XuGap.Sprint18.seam_lower
#print axioms XuGap.Sprint18.seam_obstructed
#print axioms XuGap.Sprint18.corner_laws
#print axioms XuGap.Sprint18.fundamental_threshold
