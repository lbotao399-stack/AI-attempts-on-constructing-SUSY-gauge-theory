import Paper.Dyadic

/-! # The charged product at gluino period four

Each time cosine and its negative occur together. Group the four
spatial classes by the number of negative spatial cosines. The powers
16, 48, 48, 16 count *both* charged colors. -/

namespace Paper.ReflectionTest
open Box Real
noncomputable section

def factor (d c : ℝ) : ℝ :=
  (1 + (d-c)/√(d*d+5/2-2*d*c))/2

def times (d x y : ℝ) : ℝ :=
  factor d x * factor d (-x) * (factor d y * factor d (-y))

def charged (x y : ℝ) : ℝ :=
  let r := cos (π/4)
  times (3-3*r) x y ^ 16 * times (3-r) x y ^ 48 *
  times (3+r) x y ^ 48 * times (3+3*r) x y ^ 16

def sample (j : ℕ) : ℝ :=
  charged (cos ((4-(j:ℝ))*π/16)) (cos ((4+(j:ℝ))*π/16))

namespace Box

/-- Evaluate at b = 1 - c. This keeps all interval endpoints nonnegative. -/
def block (d b : Box) : Box :=
  let r := (d*d + whole 5 / whole 2 + whole 2 * d * b - whole 2 * d).root
  (r+d+b-whole 1) / (whole 2*r)

private lemma h1 : (whole 1).Holds 1 := by simpa using exact_whole 1
private lemma h2 : (whole 2).Holds 2 := by simpa using exact_whole 2
private lemma h3 : (whole 3).Holds 3 := by simpa using exact_whole 3
private lemma h5 : (whole 5).Holds 5 := by simpa using exact_whole 5

variable {D X Y B : Box} {d x y c : ℝ}

theorem holds_block (h : D.Holds d) (k : B.Holds (1-c)) (hc : |c| ≤ 1) :
    (block D B).Holds (factor d c) := by
  have eq : d*d+5/2+2*d*(1-c)-2*d=d*d+5/2-2*d*c := by ring
  have r := ((((h.mul h).add (h5.div h2)).add ((h2.mul h).mul k)).sub (h2.mul h)).root
  rw [eq] at r
  have p : 0 < √(d*d+5/2-2*d*c) := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_nonneg (d-c),sq_le_sq.mpr (show |c| ≤ |(1:ℝ)| by simpa)]
  unfold block
  have a := (((r.add h).add k).sub h1).div (h2.mul r)
  convert a using 1
  unfold factor
  generalize √(d*d+5/2-2*d*c) = R at p ⊢
  field_simp
  ring

def four (d x y : Box) : Box :=
  block d (whole 1 - x) * block d (whole 1 + x) *
  (block d (whole 1 - y) * block d (whole 1 + y))

theorem holds_four (h : D.Holds d) (u : X.Holds x) (v : Y.Holds y)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (four D X Y).Holds (times d x y) := by
  have f {Z : Box} {z : ℝ} (e : Z.Holds z) (k : |z| ≤ 1) :
      (block D (whole 1 + Z)).Holds (factor d (-z)) :=
    holds_block h (by rw [sub_neg_eq_add]; exact h1.add e) (by rwa [abs_neg])
  exact ((holds_block h (h1.sub u) hx).mul (f u hx)).mul
    ((holds_block h (h1.sub v) hy).mul (f v hy))

def squared (x : Box) := x*x

def sixteen (x : Box) := x.squared.squared.squared.squared

theorem Holds.squared (u : X.Holds x) : X.squared.Holds (x^2) := by
  rw [sq]
  exact u.mul u

theorem Holds.sixteen (u : X.Holds x) : X.sixteen.Holds (x^16) := by
  have t := u.squared.squared.squared.squared
  rw [← pow_mul,← pow_mul,← pow_mul] at t
  exact t

def half (x : Box) := ((whole 1 + x) / whole 2).root
def other (x : Box) := ((whole 1 - x) / whole 2).root

theorem holds_half (u : X.Holds (cos x)) (h : 0 ≤ x) (k : x ≤ π) :
    X.half.Holds (cos (x/2)) := by
  rw [cos_half (by linarith) k]
  exact ((h1.add u).div h2).root

theorem holds_other (u : X.Holds (cos x)) (h : 0 ≤ x) (k : x ≤ π) :
    X.other.Holds (cos ((π-x)/2)) := by
  rw [cos_half (by linarith) (by linarith),cos_pi_sub,← sub_eq_add_neg]
  exact ((h1.sub u).div h2).root

def quarter := (whole 0).half

theorem quarter_cos : quarter.Holds (cos (π/4)) := by
  have e : (whole 0).Holds (cos (π/2)) := by simpa using exact_whole 0
  rw [show π/4 = π/2/2 by ring]
  exact holds_half e (by positivity) (by linarith [pi_pos])

def row (x y : Box) : Box :=
  let a := four (whole 3 - whole 3 * quarter) x y
  let b := four (whole 3 - quarter) x y
  let c := four (whole 3 + quarter) x y
  let d := four (whole 3 + whole 3 * quarter) x y
  (a*(b*b*b)*(c*c*c)*d).sixteen

theorem holds_row (u : X.Holds (cos x)) (v : Y.Holds (cos y)) :
    (row X Y).Holds (charged (cos x) (cos y)) := by
  have a := holds_four (h3.sub (h3.mul quarter_cos)) u v (abs_cos_le_one x) (abs_cos_le_one y)
  have b := holds_four (h3.sub quarter_cos) u v (abs_cos_le_one x) (abs_cos_le_one y)
  have c := holds_four (h3.add quarter_cos) u v (abs_cos_le_one x) (abs_cos_le_one y)
  have d := holds_four (h3.add (h3.mul quarter_cos)) u v (abs_cos_le_one x) (abs_cos_le_one y)
  have h := (((a.mul ((b.mul b).mul b)).mul ((c.mul c).mul c)).mul d).sixteen
  unfold row
  convert h using 1
  unfold charged
  ring

end Box
end
end Paper.ReflectionTest
