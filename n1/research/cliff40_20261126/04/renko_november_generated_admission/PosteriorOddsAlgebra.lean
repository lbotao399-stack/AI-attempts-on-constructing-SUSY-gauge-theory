import Std

/-!
Finite good/bad covariance, Hessian perturbation and double-copy calculations
for the conditional tagged-law argument.
The variables are signed integers. Clearing denominators extends the identities
to finite rational quadrature with arbitrary product base weights included in
the joint density. The real-coordinate Hessian lower bound, comparison of
its conjugates, Pfaffian estimates and Haar integration are treated in the
accompanying written proof. The finite identities allow zero weights.
-/
namespace PosteriorOddsAlgebra

def total {ι : Type} (f : ι → Int) : List ι → Int
  | [] => 0
  | i :: is => f i + total f is

private theorem totalSub {ι : Type} (f g : ι → Int) (s : List ι) :
    total (fun i => f i - g i) s = total f s - total g s := by
  induction s with
  | nil => simp [total]
  | cons i s ih => simp only [total, ih]; omega

private theorem totalScale {ι : Type} (c : Int) (f : ι → Int) (s : List ι) :
    total (fun i => c * f i) s = c * total f s := by
  induction s with
  | nil => simp [total]
  | cons i s ih => simp [total, ih, Int.mul_add]

private theorem totalAgree {ι : Type} {f g : ι → Int} (s : List ι)
    (h : ∀ i, f i = g i) : total f s = total g s := by
  rw [funext h]

private theorem twice (a : Int) : 2*a = a+a := by omega

local macro "collectInt" : tactic =>
  `(tactic| (simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    twice, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] <;> omega))

private theorem expandMark (a b p q r s : Int) :
    (a-b)*(p*s-q*r) = ((a*p)*s-(a*q)*r) - (p*(b*s)-q*(b*r)) := by
  collectInt

/-- Contraction of one pair of duplicate coordinates against a signed minor. -/
theorem integrateMinor {ι : Type} (s : List ι) (p q f : ι → Int) :
    total (fun i => total (fun j =>
        (f i - f j)*(p i*q j - q i*p j)) s) s =
      2*(total (fun i => f i*p i) s * total q s -
         total (fun i => f i*q i) s * total p s) := by
  simp only [expandMark, totalSub, totalScale]
  have switch (F : ι → Int) (c : Int) :
      total (fun i => F i*c) s = c * total F s := by
    rw [← totalScale]
    exact totalAgree s (fun _ => Int.mul_comm _ _)
  simp only [switch]
  collectInt

/-- Four times the covariance numerator, including the single physical
normalizer squared when it is turned into a covariance. Here row is the
first marginal and markedRow includes the second-site observable. -/
theorem fourCopyNumerator {α ι : Type} (xs : List α) (ys : List ι)
    (w : α → ι → Int) (f : α → Int) (g : ι → Int) :
    let row := fun i => total (w i) ys
    let markedRow := fun i => total (fun j => g j*w i j) ys
    total (fun i => total (fun k => (f i-f k) *
      total (fun j => total (fun l =>
        (g j-g l)*(w i j*w k l-w k j*w i l)) ys) ys) xs) xs =
    4*(total (fun i => f i*markedRow i) xs * total row xs -
       total (fun i => f i*row i) xs * total markedRow xs) := by
  dsimp only
  simp only [integrateMinor]
  have moveTwo (a b : Int) : a*(2*b) = 2*(a*b) := by collectInt
  simp only [moveTwo, totalScale, integrateMinor]
  let u := fun i => total (w i) ys
  let v := fun i => total (fun j => g j*w i j) ys
  have reorder (i k : α) :
      v i*u k-v k*u i = v i*u k-u i*v k := by rw [Int.mul_comm (v k) (u i)]
  change 2*total (fun i => total (fun k =>
    (f i-f k)*(v i*u k-v k*u i)) xs) xs =
    4*(total (fun i => f i*v i) xs*total u xs -
       total (fun i => f i*u i) xs*total v xs)
  simp only [reorder, integrateMinor]
  omega

/-- If both odds ratios are bounded by k/d, the antisymmetric density is
at most (k-d)/(k+d) times the symmetric density after clearing denominators.
The two inequalities avoid a division when both densities vanish. -/
theorem normalizedOdds (a b k d : Int)
    (forward : d*a ≤ k*b) (backward : d*b ≤ k*a) :
    -((k-d)*(a+b)) ≤ (k+d)*(a-b) ∧
      (k+d)*(a-b) ≤ (k-d)*(a+b) := by
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
  omega

/-- Cleared-denominator law of total covariance for an event and its
complement. The last term retains the differences of their actual means.
Here a,b are the good and bad masses, A,B the conditional covariances,
and f,g and h,k the two pairs of conditional means (good pair f,g).
The normalized formula follows by dividing by (a+b)^2. -/
theorem goodBadCovariance (a b A B f g h k : Int) :
    (a+b)*(a*(A+f*g)+b*(B+h*k)) - (a*f+b*h)*(a*g+b*k) =
      (a+b)*(a*A+b*B) + a*b*((f-h)*(g-k)) := by
  collectInt

private theorem totalAdd {ι : Type} (f g : ι → Int) (s : List ι) :
    total (fun i => f i + g i) s = total f s + total g s := by
  induction s with
  | nil => simp [total]
  | cons i s ih => simp only [total, ih]; omega

private theorem totalMono {ι : Type} {f g : ι → Int} (s : List ι)
    (h : ∀ i, f i ≤ g i) : total f s ≤ total g s := by
  induction s with
  | nil => exact Int.le_refl 0
  | cons i s ih => exact Int.add_le_add (h i) ih

private theorem totalSwap {ι κ : Type} (s : List ι) (t : List κ) (F : ι → κ → Int) :
    total (fun i => total (F i) t) s =
      total (fun j => total (fun i => F i j) s) t := by
  induction s with
  | nil =>
    simp only [total]
    induction t with
    | nil => rfl
    | cons j t ih => simpa only [total, Int.zero_add] using ih
  | cons i s ih => simp only [total, totalAdd, ih]

private theorem nonnegSquare (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem pairCost (x y d c : Int) (lo : -c ≤ d) (hi : d ≤ c) :
    -(2*(d*(x*y))) ≤ c*(x*x+y*y) := by
  have hc : 0 ≤ c := by omega
  rw [twice]
  by_cases h : 0 ≤ x*y
  · have hs := Int.mul_nonneg hc (nonnegSquare (x-y))
    have hd : -(c*(x*y)) ≤ d*(x*y) := by
      simpa only [Int.neg_mul] using Int.mul_le_mul_of_nonneg_right lo h
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm] at hs hd
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  · have hs := Int.mul_nonneg hc (nonnegSquare (x+y))
    have hd := Int.mul_le_mul_of_nonpos_right hi (show x*y ≤ 0 by omega)
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm] at hs hd ⊢
    omega

def quadratic {ι : Type} (s : List ι) (h : ι → ι → Int) (x : ι → Int) : Int :=
  total (fun i => total (fun j => h i j * (x i*x j)) s) s

/-- Row and column sums of an entrywise envelope bound a possibly
nonsymmetric perturbation of a coercive Hessian after conjugation.
The estimate uses the original coercivity and both Schur budgets. -/
theorem perturbedCoercivity {ι : Type} (s : List ι) (x : ι → Int)
    (H D C : ι → ι → Int) (lam eta : Int)
    (base : lam * total (fun i => x i*x i) s ≤ quadratic s H x)
    (lo : ∀ i j, -(C i j) ≤ D i j) (hi : ∀ i j, D i j ≤ C i j)
    (rows : ∀ i, total (C i) s ≤ eta) (cols : ∀ j, total (fun i => C i j) s ≤ eta) :
    (lam-eta) * total (fun i => x i*x i) s ≤ quadratic s H x + quadratic s D x := by
  let X (i : ι) := x i*x i
  have budget (K : ι → ι → Int) (r : ∀ i, total (K i) s ≤ eta) :
      total (fun i => total (fun j => X i*K i j) s) s ≤ eta * total X s := by
    simp only [totalScale]
    rw [← totalScale]
    exact totalMono s (fun i => by
      rw [Int.mul_comm eta]
      exact Int.mul_le_mul_of_nonneg_left (r i) (nonnegSquare (x i)))
  have pc (i j : ι) :
      (-2)*(D i j*(x i*x j)) ≤ X i*C i j + X j*C i j := by
    have h := pairCost (x i) (x j) (D i j) (C i j) (lo i j) (hi i j)
    simpa only [X, Int.neg_mul, Int.add_mul, Int.mul_add, Int.mul_comm (C i j)] using h
  have hb := totalMono s (fun i => totalMono s (pc i))
  simp only [totalScale, totalAdd] at hb
  have hr := budget C rows
  have hc := budget (fun i j => C j i) cols
  rw [totalSwap s s (fun i j => X j*C i j)] at hb
  dsimp only at hc
  simp only [totalScale] at hr hc hb
  change (-2)*quadratic s D x ≤ _ at hb
  change lam*total X s ≤ quadratic s H x at base
  change (lam-eta)*total X s ≤ _
  rw [Int.sub_mul]
  omega


private theorem totalPerm {ι : Type} {s t : List ι} (f : ι → Int)
    (p : s.Perm t) : total f s = total f t := by
  induction p with
  | nil => rfl
  | cons i _ ih => simp only [total, ih]
  | swap i j s => simp only [total]; omega
  | trans _ _ ih ij => exact ih.trans ij

private theorem totalMap {ι κ : Type} (f : κ → Int) (s : List ι) (σ : ι → κ) :
    total f (s.map σ) = total (fun i => f (σ i)) s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.map_cons, total, ih]

/-- Finite change of variables for a sign-reversed gradient component.
The map preserves its complete weight and permutes the integration list.
No independence is required. -/
theorem orbitGradientZero {ι : Type} (s : List ι) (σ : ι → ι) (w df : ι → Int)
    (preserves : (s.map σ).Perm s)
    (weight : ∀ i, w (σ i) = w i) (flips : ∀ i, df (σ i) = -df i) :
    total (fun i => w i*df i) s = 0 := by
  have h := totalPerm (fun i => w i*df i) preserves
  rw [totalMap] at h
  have changeSign (i : ι) : w (σ i)*df (σ i) = (-1)*(w i*df i) := by
    rw [weight, flips]
    simp only [Int.mul_neg, Int.neg_mul, Int.one_mul]
  simp only [changeSign, totalScale] at h
  rw [Int.neg_one_mul] at h
  omega

/-- At a shell point the very same old energy bounds both its Gaussian
quadratic cost and its alarm threshold. The doubled energy pays both,
leaving half the original inverse-temperature coefficient for each term. -/
theorem shellSplit (energy quadraticCost alarm beta : Int)
    (temperature : 0 ≤ beta) (gaussianBound : quadraticCost ≤ energy)
    (shellBound : alarm ≤ energy) :
    beta*quadraticCost + beta*alarm ≤ 2*(beta*energy) := by
  have hg := Int.mul_le_mul_of_nonneg_left gaussianBound temperature
  have hs := Int.mul_le_mul_of_nonneg_left shellBound temperature
  omega

#print axioms orbitGradientZero
#print axioms shellSplit
#print axioms goodBadCovariance
#print axioms perturbedCoercivity
#print axioms integrateMinor
#print axioms fourCopyNumerator
#print axioms normalizedOdds

end PosteriorOddsAlgebra

