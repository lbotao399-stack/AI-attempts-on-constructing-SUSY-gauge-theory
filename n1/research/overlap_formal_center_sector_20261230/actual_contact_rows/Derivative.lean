import Vary

/-! Differentiate both complete programs and identify their derivatives. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Majorana1655 Finset
open scoped Matrix
namespace Contact1655

structure Calculus (J : (ℂ → ℂ) → ℂ → Prop)  : Prop extends Rule J where
  mon : ∀ i, J (fun m => powers m i) (unitAt 1 i)
  shift : ∀ {f b}, J f b → J (fun m => m * f m) (f 0)

variable {J : (ℂ → ℂ) → ℂ → Prop} (L : Calculus J)
include L

theorem jet_mass {n : ℕ} (p : Expansion ℂ n) (g : ℂ → ℕ → ℂ) (dg : ℕ → ℂ)
    (h : ∀ i, J (fun m => g m i) (dg i)) :
    J (fun m => mass p (g m)) (mass p dg) := by
  induction p generalizing g dg with
  | leaf w => exact L.scale w (h 0)
  | plus l t il it => exact L.plus (il _ _ h) (it _ _ h)
  | edge a c p ih =>
    exact L.plus (L.scale a (ih g dg h))
      (L.scale (c-a) (ih (fun m => up (g m)) (up dg) (fun i => h (i+1))))

theorem jet_fixed {n : ℕ} (p : Expansion ℂ n) :
    J (rawPolynomial p) (mass p (unitAt 1)) := by
  have h := jet_mass L p powers (unitAt 1) L.mon
  have e : (fun m => mass p (powers m)) = rawPolynomial p := by
    funext m
    rw [mass_transform complexLaws.toLaws,asPolynomial]
  rwa [e] at h

theorem jet_L {n : ℕ} (p : Expansion ℂ n) :
    J (rawPolynomial p) (saturation p (unitAt 1) - n * saturation p (unitAt 0)) := by
  have h := jet_fixed L p
  rwa [coefficient_one,polynomial_zero] at h

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Ordered enumeration. The order fixes the positive Berezin orientation. -/
structure Frame (I : Type) [Fintype I] [LinearOrder I] where
  slots : List I
  inc : increasing slots
  full : slots.toFinset = univ
  count : slots.length = Fintype.card I

/-- A matching outside its legal size and parity is zero. -/
def dOrd (e : Frame I) (A C : Mat I) (rs : Rows I) :=
  let n := (Fintype.card I - rs.length) / 2
  if Fintype.card I = 2*n + rs.length then
    mass (numerator false A C n rs e.slots) (unitAt 1) else 0

omit L in
theorem fixed_formula (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (rs : Rows I) (d : ℕ) (hd : Fintype.card I = 2*d + rs.length) (m : ℂ) :
    ordinary (affine A C m) rs = rawPolynomial (numerator false A C d rs e.slots) m := by
  have h := exp_ordered A C a c m false d rs e.slots e.inc (e.count.trans hd)
  rw [e.full,asPolynomial] at h
  exact h

theorem jet_ordinary (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (rs : Rows I) :
    J (fun m => ordinary (affine A C m) rs) (dOrd e A C rs) := by
  let d := (Fintype.card I - rs.length) / 2
  unfold dOrd
  dsimp only
  split
  · rename_i h
    rw [show (fun m => ordinary (affine A C m) rs) =
      rawPolynomial (numerator false A C d rs e.slots) from
      funext (fixed_formula e A C a c rs d h)]
    exact jet_fixed L _
  · rename_i h
    have zero : (fun m => ordinary (affine A C m) rs) = fun _ => 0 := by
      funext m
      rw [ordinary,actRows_at]
      have sk := affine_skew A C a c m
      apply odd_rows sk (exp_vac _) (exp_spread _ sk)
      rw [card_univ]
      omega
    rw [zero]
    exact L.const 0



/-- Insert exactly one changed force among the raw surviving equations,
or differentiate the unfilled charged pairs. pre contains fixed rows. -/
def dRows (e : Frame I) (A C : Mat I) (os : Rows I) : Rows I → Rows I → ℂ
  | pre, [] => dOrd e A C (pre ++ os)
  | pre, x :: xs =>
    dRows e A C os (pre ++ [force A x]) xs +
    ordinary A (pre ++ force (C-A) x :: (xs.map (force A) ++ os))

theorem jet_rows (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (os pre xs : Rows I) :
    J (fun m => ordinary (affine A C m) (pre ++ (xs.map (force (affine A C m)) ++ os)))
      (dRows e A C os pre xs) := by
  induction xs generalizing pre with
  | nil => exact jet_ordinary L e A C a c (pre ++ os)
  | cons x xs ih =>
    have j := L.plus (ih (pre ++ [force A x])) (L.shift (ih (pre ++ [force (C-A) x])))
    simp only [at0,List.append_assoc,List.singleton_append] at j
    rw [dRows]
    simp only [List.map_cons,List.cons_append]
    conv =>
      lhs
      ext m
      rw [vary_force A C m x,vary_row]
    exact j

omit [LinearOrder I] in
theorem jet_contact (A C : Mat I) (x y : Row I) :
    J (fun m => hh (affine A C m) x y) (hh (C-A) x y) := by
  simp only [vary_contact]
  simpa only [zero_add] using L.plus (L.const (hh A x y)) (L.shift (L.const (hh (C-A) x y)))

/-- Matrix slope, row slopes and the negative contact slope, before
the mixed cancellations. The input equations are in source order. -/
def dExpanded (e : Frame I) (A C : Mat I) (es os : Rows I) : ℂ :=
  dNormal (hh A) (hh (C-A)) (unreduced A os) (dRows e A C os []) es.length es.reverse []

theorem jet_expanded (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) :
    J (fun m => expanded (affine A C m) es os) (dExpanded e A C es os) := by
  have h := normal_change L.toRule (fun m => hh (affine A C m)) (hh (C-A))
    (fun m => unreduced (affine A C m) os) (dRows e A C os [])
    (jet_contact L A C) (fun keep => jet_rows L e A C a c os [] keep)
    (fun _ _ _ _ => by ring) (zero_add _) es.length es.reverse []
  rw [at0] at h
  exact h

/-- Full product rule with cancellation, including arbitrary ordinary surplus. -/
theorem differentiated16 (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) :
    dExpanded e A C es os = pair es.reverse os (dOrd e A C) :=
  identify L.toRule _ _ _ _ (jet_expanded L e A C a c es os)
    (mixed_change L.toRule prod (fun m => ordinary (affine A C m)) (dOrd e A C)
      (jet_ordinary L e A C a c) es.reverse os)
    (fun m => full_formula _ (affine_skew A C a c m) es os)

def dSource (e : Frame I) (A C : Mat I) (es os : Rows I) : ℂ :=
  (-1:ℂ)^((es.length + os.length).choose 2) * dExpanded e A C es os

theorem jet_source (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) :
    J (fun m => source (affine A C m) es os) (dSource e A C es os) := by
  have h := L.scale ((-1:ℂ)^((es.length + os.length).choose 2))
    (jet_expanded L e A C a c es os)
  simp only [expanded_eq] at h
  exact h

theorem jet_balanced (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) (h : es.length = os.length) :
    dSource e A C es os = minor es os * dOrd e A C [] :=
  identify L.toRule _ _ _ _ (jet_source L e A C a c es os)
    (L.scale (minor es os) (jet_ordinary L e A C a c []))
    (fun m => balanced _ (affine_skew A C a c m) es os h)

theorem odd_balanced (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) (h : es.length = os.length) (d : ℕ)
    (size : Fintype.card I = 2*d) (zero : exponential A univ = 0) :
    source A es os = 0 ∧
    dSource e A C es os =
      minor es os * saturation (numerator false A C d [] e.slots) (unitAt 1) := by
  constructor
  · rw [balanced _ a es os h,zero,mul_zero]
  · rw [jet_balanced L e A C a c es os h]
    have p := fixed_formula e A C a c [] d (by simpa) 0
    rw [at0,polynomial_zero] at p
    change exponential A univ = _ at p
    rw [zero] at p
    have f := jet_fixed L (numerator false A C d [] e.slots)
    rw [coefficient_one,polynomial_zero,← p,mul_zero,sub_zero] at f
    exact congrArg (minor es os * ·) (identify L.toRule _ _ _ _
      (jet_ordinary L e A C a c []) f (fixed_formula e A C a c [] d (by simpa)))

end Contact1655
