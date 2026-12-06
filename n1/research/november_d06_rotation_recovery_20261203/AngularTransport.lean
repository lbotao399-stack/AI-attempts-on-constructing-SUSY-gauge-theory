import Lean

/-!
Finite coefficient identities for the angular mass-source Ward calculation.
A periodic row is represented by its sites, forward and backward shifts, and
a permutation certificate for the forward shift. The integer-valued version
uses no sign or positivity assumption on the arrays. The proofs are additive
or polynomial identities, not estimates on the original signed expectation.
-/
namespace AngularTransport

private def total {S : Type} (sites : List S) (h : S → Int) : Int :=
  (sites.map h).sum

private theorem perm_total {S : Type} {xs ys : List S} (h : S → Int)
    (p : xs.Perm ys) : total xs h = total ys h := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_sub {S : Type} (xs : List S) (a b : S → Int) :
    total xs (fun x => a x - b x) = total xs a - total xs b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total] at *; omega

private theorem shift_total {S : Type} (xs : List S) (T : S → S)
    (perm : (xs.map T).Perm xs) (h : S → Int) :
    total xs (fun x => h (T x)) = total xs h := by
  have hs := perm_total h perm
  simpa [total, List.map_map, Function.comp_def] using hs

/-- The difference of the node and bond summands is an exact coboundary
    G(x)-G(Tx), with G(x) = M(x) (f(x)-f(T⁻¹x)). -/
private theorem coboundary (m n fm f fp : Int) :
    m * (fp - fm) - (m+n) * (fp-f) = m * (f-fm) - n * (fp-f) := by
  simp only [Int.mul_sub, Int.add_mul]
  omega

/-- Central difference weighted by site mass equals a forward difference
    weighted by the sum of both endpoint masses. Multiply the physical
    derivative identity through by 2a. -/
theorem periodicMassBond {S : Type} (xs : List S) (T Tinv : S → S)
    (perm : (xs.map T).Perm xs) (back : ∀ x, Tinv (T x) = x) (m f : S → Int) :
    (xs.map (fun x => m x * (f (T x) - f (Tinv x)))).sum =
    (xs.map (fun x => (m x + m (T x)) * (f (T x)-f x))).sum := by
  let src (x : S) := m x * (f (T x) - f (Tinv x))
  let bond (x : S) := (m x + m (T x)) * (f (T x)-f x)
  let G (x : S) := m x * (f x - f (Tinv x))
  have eq : (fun x => src x - bond x) = fun x => G x - G (T x) := by
    funext x
    simpa [src, bond, G, back] using coboundary (m x) (m (T x)) (f (Tinv x)) (f x) (f (T x))
  have diff := congrArg (total xs) eq
  rw [total_sub, total_sub, shift_total xs T perm G] at diff
  change total xs src = total xs bond
  omega

/-- The exact integrated residual after the oriented mixed bond 2B is
    used in place of the sum of the two endpoint mass observables. -/
theorem periodicBondResidual {S : Type} (xs : List S) (T Tinv : S → S)
    (perm : (xs.map T).Perm xs) (back : ∀ x, Tinv (T x) = x)
    (m b g f : S → Int) (polar : ∀ x, m x + m (T x) - 2*b x = g x) :
    (xs.map (fun x => m x * (f (T x) - f (Tinv x)))).sum -
    (xs.map (fun x => (2*b x) * (f (T x)-f x))).sum =
    (xs.map (fun x => g x * (f (T x)-f x))).sum := by
  rw [periodicMassBond xs T Tinv perm back]
  change total xs _ - total xs _ = total xs _
  rw [← total_sub]
  apply congrArg (total xs)
  funext x
  rw [← polar x, Int.sub_mul]

/-- A symmetric odd-field pairing, such as one coefficient of χᵀ C ψ.
    The symmetry sign is positive from the two minus signs (skew C and
    odd generator exchange). Transport of y preserves its self-pairing.
    In the physical convention m=Q/2, b=B/2, with Q(x)=⟨x,x⟩ and
    B(x,y)=⟨x,Uy⟩. This statement is twice the mass polarization. -/
theorem covariantGradient {V : Type} [Sub V] (pair : V → V → Int)
    (leftSub : ∀ a b c, pair (a-b) c = pair a c - pair b c)
    (rightSub : ∀ a b c, pair a (b-c) = pair a b - pair a c)
    (symmetric : ∀ a b, pair a b = pair b a)
    (U : V → V) (x y : V) (isometry : pair (U y) (U y) = pair y y) :
    pair x x + pair y y - 2 * pair x (U y) =
    pair (x-U y) (x-U y) := by
  rw [leftSub, rightSub, rightSub, symmetric (U y) x, isometry]
  omega

private theorem total_add {S : Type} (xs : List S) (a b : S → Int) :
    total xs (fun x => a x + b x) = total xs a + total xs b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total] at *; omega

private theorem total_zero {S : Type} (xs : List S) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [total] using ih

private theorem total_cons {S : Type} (x : S) (xs : List S) (h : S → Int) :
    total (x :: xs) h = h x + total xs h := rfl

private theorem total_swap {S R : Type} (xs : List S) (ys : List R) (h : S → R → Int) :
    total xs (fun i => total ys (h i)) = total ys (fun j => total xs (fun i => h i j)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    simp only [total_cons, total_add, ih]

/-- Exterior degree-two coefficient on the ordered basis generator e_p∧e_q;
    A and B specify the degree-one coefficient of each spin-colour entry. -/
def pairCoeff {I E : Type} (slots : List I) (C : I → I → Int)
    (A B : I → E → Int) (p q : E) : Int :=
  total slots (fun i => total slots (fun j =>
    C i j * (A i p * B j q - A i q * B j p)))

/-- Concrete verification of the symmetric pairing used above for any skew
    spin-colour form, with no invertibility and no choice of gamma matrices. -/
theorem oddSkewSymmetric {I E : Type} (slots : List I) (C : I → I → Int)
    (skew : ∀ i j, C i j = -C j i) (A B : I → E → Int) (p q : E) :
    pairCoeff slots C A B p q = pairCoeff slots C B A p q := by
  unfold pairCoeff
  rw [total_swap]
  apply congrArg (total slots)
  funext j
  apply congrArg (total slots)
  funext i
  rw [skew i j, Int.neg_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm (A i p) (B j q), Int.mul_comm (A i q) (B j p)]
  omega

private abbrev Mode := Bool × Fin 3

private def atOrigin (c : Fin 3) (m : Mode) : Int :=
  if m = (false, c) then 1 else 0

private def wedge3 (a b c : Mode → Int) (i j k : Mode) : Int :=
  a i * (b j*c k - b k*c j) - a j * (b i*c k - b k*c i)
    + a k * (b i*c j - b j*c i)

/-- Degree-three part of the ordinary even Leibniz variation of the
    three distinct colours, evaluated on three ordered basis modes. -/
def tripleVariation (H : Fin 3 → Bool × Fin 3 → Int)
    (i j k : Bool × Fin 3) : Int :=
  wedge3 (H 0) (atOrigin 1) (atOrigin 2) i j k +
  wedge3 (atOrigin 0) (H 1) (atOrigin 2) i j k +
  wedge3 (atOrigin 0) (atOrigin 1) (H 2) i j k

/-- Two modes at the original site, one at the displaced site. Cyclic order
    gives a positive coefficient for each missing colour. All onsite orbits
    of the on-site cubic have zero in these mixed degrees. -/
theorem splitCoefficients (H : Fin 3 → Bool × Fin 3 → Int) (k : Fin 3) :
    tripleVariation H (false,1) (false,2) (true,k) = H 0 (true,k) ∧
    tripleVariation H (false,2) (false,0) (true,k) = H 1 (true,k) ∧
    tripleVariation H (false,0) (false,1) (true,k) = H 2 (true,k) := by
  simp [tripleVariation, wedge3, atOrigin, Fin.reduceFinMk, Int.mul_sub]

/-- Scalar first-moment calibration forces off-site coefficient mass at
    least |velocity|/radius. Apply to one missing-colour diagonal, or to the
    trace of each hopping matrix; integer units clear rational mesh factors. -/
theorem calibratedCost {S : Type} (bonds : List S) (d h : S → Int)
    (radius : Nat) (bounded : ∀ y ∈ bonds, (d y).natAbs ≤ radius) :
    ((bonds.map (fun y => d y * h y)).sum).natAbs ≤
      radius * (bonds.map (fun y => (h y).natAbs)).sum := by
  induction bonds with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (bounded x List.mem_cons_self))
      (ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy)))

#print axioms periodicMassBond
#print axioms periodicBondResidual
#print axioms covariantGradient
#print axioms oddSkewSymmetric
#print axioms splitCoefficients
#print axioms calibratedCost

end AngularTransport
