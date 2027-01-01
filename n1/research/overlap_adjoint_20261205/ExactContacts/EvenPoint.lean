import ExactContacts.EvenSpectrum

/-!
# The complement bound on the measured side

Use the pointwise estimate of WideMeasure with the gap on the
orthogonal complement. There is no intervening probe partition.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Module
open XuGap.MagneticGrid (Selection Fields)
open scoped Matrix.L2OpNorm
variable {s : Selection} {B C : ℝ} {U : Config n}

theorem EvenTime.point (g : EvenTime s B n) (d : Band U B)
    (a : ColumnControl s |2*B+s.D| d.F) (p : 0 ≤ C)
    (h : loops (seam U) (C*(n:ℝ)⁻¹^2)) (u : Fields n) (hu : u ∈ (missing d.F)ᗮ)
    (x : Site n) : ‖u x‖ ≤ complementCost C s * ‖bandDirac d.F u‖ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have e := s.shift.1
  have r : (2*B+1)*(n:ℝ)⁻¹^2 ≤ (96+192/s.ε)*(s.ε/(192*n)) := by
    have w := (div_le_iff₀ e).mp g.cost
    have pn := zero_lt_one.trans_le hn
    calc
      _ ≤ ((n:ℝ)*s.ε/2+n)*(n:ℝ)⁻¹^2 := mul_le_mul_of_nonneg_right
        (by linarith only [w,hn,s.hD,le_abs_self (2*B+s.D)]) (sq_nonneg _)
      _ = _ := by field_simp; ring
  refine (point_graph g.eight p h d u x).trans ?_
  rw [complementCost,mul_assoc (pointCost C)]
  apply mul_le_mul_of_nonneg_left _ (pointCost_pos p).le
  linarith only [mul_le_mul_of_nonneg_right r (norm_nonneg u),
    mul_le_mul_of_nonneg_left (a.reduced u hu) (by positivity : 0 ≤ 96+192/s.ε)]

theorem determinant_four {d : Band U B} {m : ℕ} {Z : Reading d m} (o : Ordered Z)
    (z : d.C₀ = 0) (j : Function.Injective (plusRead (physicalPlus n) (occupied d.F)))
    (size : m + 4 = 6*n^4) {u v : Fields n} (b : PairedRead d.F u v)
    (A : Config n) {k : ℕ} (V : Roster (occupied d.H) k) (hk : fineKet A = V.ket) :
    Z.D.det = (fourWeight A : ℂ) ∧
    ∀ f g : Site n → ℝ, ∀ c : ℝ, barePair (plusKet n) (fineKet A) f g c =
      (c:ℂ)^2*((fourWeight A:ℂ) * slotPair f g (asSite u) (asSite (gridJ physicalJ u))
        (asSite v) (asSite (gridJ physicalJ v))) := by
  obtain ⟨T⟩ := slope_exists j
  obtain ⟨_,u₀,eu⟩ := plus_choice n
  have nz := injective_det Z j
  have f := XuGap.MagneticGrid.exact_pair o z T u₀ V size nz b.left b.right b.un b.vn b.uv b.uj
  have r (a b : Site n → ℝ) (c : ℝ) := f a b c
  simp only [← eu,← hk] at r
  have t := r 1 1 1
  simp only [four_saturated,slot_one b.un b.vn b.uv b.uj,Complex.ofReal_one,one_pow,one_mul,
    mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat] at t
  have e : Z.D.det = (fourWeight A : ℂ) := by linear_combination -t/2
  simp only [e] at r
  exact ⟨e,r⟩

end ExactContacts.Marked
