import ExactContacts.CoverGeometry
import ExactContacts.Joint

/-! # The same centered sampling grid inside the cover chart -/

noncomputable section
open Filter GoT LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Cover

variable {n m : ℕ}

def pad (e : 2*m ≤ n) (i : Fin (2*m)) : Fin n :=
  ⟨i.val + (n/2 - m),by omega⟩

def includeSite (e : 2*m ≤ n) (x : Site (2*m)) : Site n :=
  (pad e x.1,pad e x.2.1,pad e x.2.2.1,pad e x.2.2.2)

theorem included (e : 2*m ≤ n) (x : Site (2*m)) (μ : Fin 4) :
    coord (includeSite e x) μ = pad e (coord x μ) := by fin_cases μ <;> rfl

theorem injective (e : 2*m ≤ n) : Function.Injective (includeSite e) := by
  intro x y h
  refine ext fun μ => ?_
  have t := congrArg (fun z => (coord z μ).val) h
  simp only [included,pad] at t
  exact Fin.ext (Nat.add_right_cancel t)

theorem half (a : Even n) : ((n / 2 : ℕ) : ℝ) = (n : ℝ)/2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  exact_mod_cast Nat.div_mul_cancel a.two_dvd

theorem pad_range (e : 2*m ≤ n) (a : Even n) (i : Fin n)
    (u : |(i.val : ℝ) - (n : ℝ)/2| < m) : ∃ q, pad e q = i := by
  rw [← half a] at u
  obtain ⟨l,r⟩ := abs_lt.mp u
  have v : n/2 < i.val + m := by
    exact_mod_cast (show ((n/2 : ℕ) : ℝ) < (i.val : ℝ) + m by linarith)
  have w : i.val < n/2 + m := by
    exact_mod_cast (show (i.val : ℝ) < ((n/2 : ℕ) : ℝ) + m by linarith)
  refine ⟨⟨i.val - (n/2-m),by omega⟩,Fin.ext ?_⟩
  simp only [pad]
  omega

def point (a : ℝ) (x : Site (2*m)) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    a * ((coord x (μ-1)).val - (m : ℝ))

variable {tr : Trajectory} (b : Box tr)

theorem fits_box {i : ℕ} (h : 2*b.d ≤ tr.side i) (N : ℕ) :
    2 * (b.lattice N).n ≤ tr.size i N := by
  have e : (2 : ℝ) * (b.lattice N).n ≤ (tr.size i N : ℝ) := by
    apply le_of_mul_le_mul_right _ (tr.a_pos N)
    rw [mul_assoc,b.side]
    exact h.trans_eq (tr.lattice_side i N).symm
  exact_mod_cast e

theorem same_grid {i N : ℕ} (e : 2*m ≤ tr.size i N) (x : Site (2*m)) :
    tr.pos i N (includeSite e x) = point (tr.a N) x := by
  ext μ
  change tr.a N * ((coord (includeSite e x) (μ-1)).val - (tr.size i N : ℝ)/2) =
    tr.a N * ((coord x (μ-1)).val - (m : ℝ))
  rw [included]
  simp only [pad,Nat.cast_add,Nat.cast_sub (show m ≤ tr.size i N / 2 by omega),
    half (tr.lattice i N).even]
  ring

theorem inside {i N : ℕ} (e : 2*(b.lattice N).n ≤ tr.size i N)
    (x : Site (tr.size i N)) (u : ∀ μ, |tr.pos i N x μ| < b.d) :
    x ∈ Set.range (includeSite e) := by
  have v (μ : Fin 4) :
      |((coord x μ).val : ℝ) - (tr.size i N : ℝ)/2| < (b.lattice N).n := by
    have w := u (μ+1)
    change |tr.a N * ((coord x (μ+1-1)).val - (tr.size i N : ℝ)/2)| < b.d at w
    rw [abs_mul,abs_of_pos (tr.a_pos N),add_sub_cancel_right,← b.side N,mul_comm] at w
    exact lt_of_mul_lt_mul_right w (tr.a_pos N).le
  choose q g using fun μ => pad_range e (tr.lattice i N).even _ (v μ)
  exact ⟨(q 0,q 1,q 2,q 3),Prod.ext (g 0) (Prod.ext (g 1) (Prod.ext (g 2) (g 3)))⟩

theorem sums {i : ℕ} (h : 2*b.d ≤ tr.side i) (N : ℕ) (F : E4 → ℂ)
    (z : ∀ x, F x ≠ 0 → ∀ μ, |x μ| < b.d) :
    (∑ y : Site (2*(b.lattice N).n), F (point (tr.a N) y)) =
      ∑ x, F (tr.pos i N x) := by
  have e := fits_box b h N
  refine Fintype.sum_of_injective (includeSite e) (injective e) _ _ (fun x t => ?_)
    fun y => by rw [same_grid]
  exact by_contra fun u => t (inside b e x (z _ u))

end ExactContacts.Cover
