import Std

/-! Coefficient of p₀ p₁ h₁ h₀ in the connected square.
Use Gaussian integers to clear denominators in finite contractions.
All formulas before the positivity lemmas are polynomial identities. -/
namespace OddPair

abbrev Z := Int × Int
def mul (a b : Z) : Z :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
def conj (a : Z) : Z := (a.1,-a.2)
def neg (a : Z) : Z := (-a.1,-a.2)
def sq (a : Z) : Int := a.1*a.1+a.2*a.2
def add (a b : Z) : Z := (a.1+b.1,a.2+b.2)
def sub (a b : Z) : Z := (a.1-b.1,a.2-b.2)

theorem swap (a b : Z) : mul a b = mul b a := by
  simp only [mul, Int.mul_comm b.1 a.1, Int.mul_comm b.2 a.2,
    Int.mul_comm b.1 a.2, Int.mul_comm b.2 a.1, Int.add_comm (a.2*b.1)]

theorem self_conj (a : Z) : mul a (conj a) = (sq a,0) := by
  simp only [mul, conj, sq, Int.mul_neg, Int.mul_comm a.2 a.1]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem neg_conj (a : Z) : mul a (neg (conj a)) = (-sq a,0) := by
  simp only [mul, neg, conj, sq, Int.neg_neg, Int.mul_neg, Int.mul_comm a.2 a.1]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

structure Block where
  a : Z
  b : Z
  c : Z
  d : Z

def pair (x y : Z) : Block := ⟨x,y,neg (conj y),conj x⟩
def minor (D : Block) := sub (mul D.a D.d) (mul D.b D.c)
-- The four surviving orders come from (00)(11), (01)(10),
-- (10)(01), (11)(00). Odd moves count inversions in p₀ p₁ h₁ h₀.
def squareCoeff (D : Block) :=
  add (sub (mul D.a D.d) (mul D.b D.c)) (sub (mul D.d D.a) (mul D.c D.b))

theorem divisor (D : Block) :
    squareCoeff D = add (minor D) (minor D) := by
  rw [squareCoeff, swap D.d, swap D.c]
  rfl

theorem det_pair (x y : Z) : minor (pair x y) = (sq x + sq y, 0) := by
  simp only [minor, pair, self_conj, neg_conj, sub]
  exact Prod.ext (by dsimp; omega) (by rfl)

theorem paired_square (x y : Z) :
    squareCoeff (pair x y) = (2 * (sq x + sq y), 0) := by
  rw [divisor, det_pair]
  exact Prod.ext (by simp only [add]; omega) (by rfl)

theorem sq_nn (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sq_nonneg (x : Z) : 0 ≤ sq x := Int.add_nonneg (sq_nn x.1) (sq_nn x.2)

theorem sq_zero (x : Z) : sq x = 0 ↔ x = (0,0) := by
  constructor
  · intro h
    have a := sq_nn x.1
    have b := sq_nn x.2
    unfold sq at h
    have ha : x.1*x.1 = 0 := by omega
    have hb : x.2*x.2 = 0 := by omega
    exact Prod.ext ((Int.mul_eq_zero.mp ha).elim id id) ((Int.mul_eq_zero.mp hb).elim id id)
  · rintro rfl
    rfl

-- An independent real covariance factor contributes one paired block
-- per column. A mean translation adds the same disconnected product.
def energy : List (Z × Z) → Int
  | [] => 0
  | v :: vs => (minor (pair v.1 v.2)).1 + energy vs

theorem energy_nonneg (vs : List (Z × Z)) : 0 ≤ energy vs := by
  induction vs with
  | nil => exact Int.le_refl _
  | cons v vs ih =>
    rw [energy, det_pair]
    exact Int.add_nonneg (Int.add_nonneg (sq_nonneg _) (sq_nonneg _)) ih

theorem crossing_lower (vs : List (Z × Z)) (v : Z × Z)
    (h : v ∈ vs) : sq v.1 ≤ energy vs := by
  induction vs with
  | nil => simp at h
  | cons w ws ih =>
    rw [energy, det_pair]
    rcases List.mem_cons.mp h with eq|hh
    · subst w
      have := energy_nonneg ws
      have := sq_nonneg v.2
      dsimp
      omega
    · have := ih hh
      have := sq_nonneg w.1
      have := sq_nonneg w.2
      dsimp
      omega

theorem connected (base : Z) (vs : List (Z × Z)) :
    sub (add base (energy vs,0)) base = (energy vs,0) := by
  exact Prod.ext (by simp only [add, sub]; omega) (by simp only [add, sub]; omega)

theorem positive (vs : List (Z × Z)) (v : Z × Z) (h : v ∈ vs)
    (hn : v.1 ≠ (0,0)) : 0 < energy vs := by
  have := crossing_lower vs v h
  have := sq_nonneg v.1
  have hx : sq v.1 ≠ 0 := fun e => hn ((sq_zero _).mp e)
  omega

end OddPair
