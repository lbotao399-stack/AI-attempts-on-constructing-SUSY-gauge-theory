import MarkedProduct.Incompatible

/-! The two-point ratio extremes are attained. A zero in a suffix can erase every constraint on the prefix. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def two (x y : ℝ) (j : ℕ) : ℝ := if j = 0 then x else y

theorem two_read (x y : ℝ) :
    first (two x y) 1 = x ∧ last (two x y) 0 2 = x * y ∧ last (two x y) 1 2 = y := by
  rw [from_zero]
  have j : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  simp [first,last,two,Finset.prod_range_succ,j]

theorem reverse_value {v : ℕ → ℝ} {s N : ℕ} {x y : ℝ}
    (e : last v s N * x = y)
    (p : |x-1| ≤ 1/4) (h : |y-1| ≤ 1/4) :
    Placement v One s N := by
  refine ⟨x,y,?_,?_,?_⟩
  · simp only [last,One, Finset.prod_const_one,Complex.ofReal_one,one_mul,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal e
  · simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using p
  · simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using h

theorem low_hit :
    Joint (two (9/25) (5/3)) One 1 2 ∧
      |first (two (9/25) (5/3)) 1| = (9/25)*|first One 1| := by
  obtain ⟨a,b,c⟩ := two_read (9/25) (5/3)
  refine ⟨⟨by decide,fun _ _ => one_ne_zero,?_,?_⟩,?_⟩
  · exact reverse_value (x := 5/4) (y := 3/4) (by rw [b]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  · exact reverse_value (x := 3/4) (y := 5/4) (by rw [c]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  · rw [a]
    norm_num [first,One]

theorem high_hit :
    Joint (two (25/9) (3/5)) One 1 2 ∧
      |first (two (25/9) (3/5)) 1| = (25/9)*|first One 1| := by
  obtain ⟨a,b,c⟩ := two_read (25/9) (3/5)
  refine ⟨⟨by decide,fun _ _ => one_ne_zero,?_,?_⟩,?_⟩
  · exact reverse_value (x := 3/4) (y := 5/4) (by rw [b]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  · exact reverse_value (x := 5/4) (y := 3/4) (by rw [c]; norm_num) (by rw [abs_le]; norm_num) (by rw [abs_le]; norm_num)
  · rw [a]
    norm_num [first,One]

theorem erased (x : ℝ) :
    Placement (two x 0) (two 1 0) 0 2 ∧ Placement (two x 0) (two 1 0) 1 2 ∧
    first (two x 0) 1 = x ∧ first (two 1 0) 1 = 1 := by
  obtain ⟨a,b,c⟩ := two_read x 0
  obtain ⟨p,q,r⟩ := two_read 1 0
  exact ⟨⟨1,1,by simp [b,q],by norm_num,by norm_num⟩,
    ⟨1,1,by simp [c,r],by norm_num,by norm_num⟩, a,p⟩

end MarkedProduct

#print axioms MarkedProduct.two_read
#print axioms MarkedProduct.reverse_value
#print axioms MarkedProduct.low_hit
#print axioms MarkedProduct.high_hit
#print axioms MarkedProduct.erased
