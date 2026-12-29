import XuGap.Sprint18FundamentalWalk
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
Integer coordinates of the complete read graph. Apply once per axis.
The modulus is the original torus side in this coordinate. No injective
lift or equality of the two directed adjacency lists is an input.
-/

namespace XuGap.Sprint18

variable {V : Type*} {E : V → V → Type*} {r x y : V}
variable (T : Routes E r) (d : Field E ℤ)

def disp : {x y : V} → Walk E x y → ℤ
  | _, _, .nil _ => 0
  | _, _, .edge e => d e
  | _, _, .rev p => -disp p
  | _, _, .join p q => disp p + disp q

def spanCost : {x y : V} → Walk E x y → ℤ
  | _, _, .nil _ => 0
  | _, _, .edge e => |d e|
  | _, _, .rev p => spanCost p
  | _, _, .join p q => spanCost p + spanCost q

theorem disp_bound (w : Walk E x y) : |disp d w| ≤ spanCost d w := by
  induction w with
  | nil => simp [disp, spanCost]
  | edge => exact le_rfl
  | rev p ih => simpa only [disp, spanCost, abs_neg] using ih
  | join p q hp hq => exact (abs_add_le _ _).trans (add_le_add hp hq)

variable {n : ℤ} (a : V → ℤ)

/-- Only endpoint consistency modulo the native period is used here. -/
theorem disp_mod
    (hs : ∀ ⦃u v⦄ (e : E u v), d e ≡ a v - a u [ZMOD n]) (w : Walk E x y) :
    disp d w ≡ a y - a x [ZMOD n] := by
  induction w with
  | nil => simp [disp]
  | edge e => exact hs e
  | rev p ih => simpa only [disp, neg_sub] using ih.neg
  | join p q hp hq =>
    apply (hp.add hq).trans
    apply congrArg (fun t : ℤ => t % n)
    ring

theorem short_zero {z : ℤ} (hm : z ≡ 0 [ZMOD n]) (hz : |z| < n) :
    z = 0 := by
  by_contra hn
  have hpos : 0 < |z| := abs_pos.mpr hn
  have hd : n ∣ |z| := (dvd_abs _ _).mpr (Int.modEq_zero_iff_dvd.mp hm)
  exact (not_le.mpr hz) (Int.le_of_dvd hpos hd)

/-- The axial coordinate produced by the selected routes. -/
def coord (v : V) := a r + disp d (T.path v)

theorem coord_mod (hs : ∀ ⦃u v⦄ (e : E u v), d e ≡ a v - a u [ZMOD n]) (v : V) :
    coord T d a v ≡ a v [ZMOD n] := by
  apply ((disp_mod d a hs (T.path v)).add_left (a r)).trans
  apply congrArg (fun t : ℤ => t % n)
  ring

/-- A finite list of strict bounds on fundamental walks constructs a
consistent potential on *every* edge, including overlaps and self-reads. -/
theorem lift_edges (hs : ∀ ⦃u v⦄ (e : E u v), d e ≡ a v - a u [ZMOD n])
    (hc : ∀ ⦃u v⦄ (e : E u v), spanCost d (loopAt T e) < n) (e : E x y) :
    coord T d a y - coord T d a x = d e := by
  have hm := disp_mod d a hs (loopAt T e)
  rw [sub_self] at hm
  have hz := short_zero hm ((disp_bound d _).trans_lt (hc e))
  simp only [loopAt, disp] at hz
  unfold coord
  omega

theorem lift_all (hs : ∀ ⦃u v⦄ (e : E u v), d e ≡ a v - a u [ZMOD n])
    (hc : ∀ ⦃u v⦄ (e : E u v), spanCost d (loopAt T e) < n) (w : Walk E x y) :
    disp d w = coord T d a y - coord T d a x := by
  induction w with
  | nil => simp [disp]
  | edge e => exact (lift_edges T d a hs hc e).symm
  | rev p ih => rw [disp, ih, neg_sub]
  | join p q hp hq => rw [disp, hp, hq]; ring

/-- Instead of walking every chord, one may pay two route radii and
one extra step. A repeated vertex along the tree is allowed. -/
theorem radius_test {R B : ℤ} (hr : ∀ v, spanCost d (T.path v) ≤ R)
    (hb : ∀ ⦃u v⦄ (e : E u v), |d e| ≤ B)
    (hs : 2 * R + B < n) (e : E x y) : spanCost d (loopAt T e) < n := by
  simp only [loopAt, spanCost]
  have hx := hr x
  have hy := hr y
  have h := hb e
  omega

/-- A single root bound supplies the displacement margin even for pairs
that have not yet been declared adjacent on either torus. -/
theorem pair_margin {R B v : ℤ} (hr : ∀ t, spanCost d (T.path t) ≤ R)
    (hb : |v| ≤ B) (hs : 2 * R + B < n) (u w : V) :
    |coord T d a w - coord T d a u| + |v| < n := by
  have h₁ := (disp_bound d _).trans (hr u)
  have h₂ := (disp_bound d _).trans (hr w)
  unfold coord
  rw [add_sub_add_left_eq_sub]
  have hh := (abs_sub _ _).trans (add_le_add h₂ h₁)
  omega

/-- For an eligible displacement v, adjacency is equivalent to equality
on the lift. v = 0 treats all aliases, including repeated tag keys. -/
theorem adjacency {X Y v : ℤ} (hs : |Y - X| + |v| < n) :
    (Y ≡ X + v [ZMOD n]) ↔ Y = X + v := by
  constructor
  · intro h
    have hm : Y - (X + v) ≡ 0 [ZMOD n] := by
      simpa only [sub_self] using h.sub_right (X + v)
    apply sub_eq_zero.mp
    apply short_zero hm
    rw [← sub_sub]
    exact (abs_sub _ _).trans_lt hs
  · rintro rfl
    exact Int.ModEq.rfl

/-- Compare observed directed edges, not the partition of the ambient
tori into cycles. Both periods must describe the same lifted arguments. -/
theorem common_adjacency {N X Y v p q u w : ℤ}
    (hp : X ≡ p [ZMOD n]) (hq : Y ≡ q [ZMOD n])
    (hu : X ≡ u [ZMOD N]) (hw : Y ≡ w [ZMOD N])
    (hN : n ≤ N) (hs : |Y - X| + |v| < n) :
    (q ≡ p + v [ZMOD n]) ↔ (w ≡ u + v [ZMOD N]) := by
  constructor
  · intro h
    have he := (adjacency hs).mp ((hq.trans h).trans (hp.add_right v).symm)
    exact hw.symm.trans (((adjacency (hs.trans_le hN)).mpr he).trans (hu.add_right v))
  · intro h
    have he := (adjacency (hs.trans_le hN)).mp ((hw.trans h).trans (hu.add_right v).symm)
    exact hq.symm.trans (((adjacency hs).mpr he).trans (hp.add_right v))

/-- One nonzero coordinate rules out an entirely observed translation
cycle. The windows must include their last (closing) adjacency test. -/
theorem missing_site {v : ℤ} (hv : v ≠ 0) (X : ℕ → ℤ) {m : ℕ} (hm : 0 < m)
    (ha : ∀ j < m, X (j+1) ≡ X j + v [ZMOD n])
    (hs : ∀ j < m, |X (j+1) - X j| + |v| < n) : X m ≠ X 0 := by
  have sum : ∀ i ≤ m, X i = X 0 + (i : ℤ) * v := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [(adjacency (hs i hi)).mp (ha i hi), ih (by omega), Nat.cast_succ]
      ring
  intro he
  have hzero : (m : ℤ) * v = 0 := by
    have h := sum m le_rfl
    omega
  exact (mul_ne_zero (by omega : (m : ℤ) ≠ 0) hv) hzero

/-- The strict margin cannot be replaced by injectivity alone. On the
three-site interval, the missing test is the closing jump from 2 to 0. -/
theorem alias_at_threshold :
    |(0 : ℤ) - 2| + |(1 : ℤ)| = 3 ∧
    (0 ≡ 2 + 1 [ZMOD 3]) ∧ ¬ (0 ≡ 2 + 1 [ZMOD 9]) := by
  decide

end XuGap.Sprint18

#print axioms XuGap.Sprint18.disp_bound
#print axioms XuGap.Sprint18.disp_mod
#print axioms XuGap.Sprint18.short_zero
#print axioms XuGap.Sprint18.coord_mod
#print axioms XuGap.Sprint18.lift_edges
#print axioms XuGap.Sprint18.lift_all
#print axioms XuGap.Sprint18.radius_test
#print axioms XuGap.Sprint18.adjacency
#print axioms XuGap.Sprint18.common_adjacency
#print axioms XuGap.Sprint18.missing_site
#print axioms XuGap.Sprint18.alias_at_threshold
#print axioms XuGap.Sprint18.pair_margin
