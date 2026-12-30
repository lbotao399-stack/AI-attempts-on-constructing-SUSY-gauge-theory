import Std

/-!
# Signed adjoint transport and the mass-one half overlap on a finite four-torus

This file is independent of Mathlib. Scalar operations below need only their
listed identities. In the complex specialization they are ordinary addition,
negation, division by two and multiplication by i. The hypothesis on the
spectral sign is local to the given Wilson matrix. No inverse for D occurs.

Coordinates use side n+1, so the results apply in particular to every positive
even side. The four antiperiodic cuts are at the last site on each axis.
The four spin coordinates are in the chiral basis. Color is the real Cartesian
adjoint basis, complexified for the Dirac operator.
-/

set_option autoImplicit false
namespace FlatOperator

abbrev Axis := Fin 4
abbrev Spin := Fin 4
abbrev Color := Fin 3
abbrev Site (n : Nat) := Axis → Fin (n+1)
abbrev Field (K : Type) (n : Nat) := Site n → Spin → Color → K
abbrev Op (K : Type) (n : Nat) := Field K n → Field K n

/-- (-1)^s I^p J^q with I² = J² = -1 and J I = -I J. -/
structure Q8 where
  s : Bool
  p : Bool
  q : Bool
  deriving DecidableEq

def unitQ : Q8 := ⟨false, false, false⟩
def axisQ (c : Color) : Q8 := ⟨false, c != 1, c != 0⟩
def central (z : Bool) (u : Q8) : Q8 := ⟨z ^^ u.s, u.p, u.q⟩
def prodQ (u v : Q8) : Q8 :=
  ⟨u.s ^^ v.s ^^ (u.p && v.p) ^^ (u.q && v.q) ^^ (u.q && v.p),
   u.p ^^ v.p, u.q ^^ v.q⟩
def invQ (u : Q8) : Q8 := central (u.p || u.q) u
def adMinus (u : Q8) (c : Color) : Bool :=
  (u.p && (axisQ c).q) ^^ (u.q && (axisQ c).p)

theorem inverseLaw (u : Q8) : prodQ u (invQ u) = unitQ ∧ prodQ (invQ u) u = unitQ := by
  rcases u with ⟨s,p,q⟩
  revert s p q
  decide

/-- The sign in the hopping code is computed by conjugation in Q8. -/
theorem conjugation (u : Q8) (c : Color) :
    prodQ (prodQ u (axisQ c)) (invQ u) = central (adMinus u c) (axisQ c) := by
  rcases u with ⟨s,p,q⟩
  revert s p q c
  decide

variable {K : Type} {n : Nat}

def nextCoord (j : Fin (n+1)) : Fin (n+1) :=
  if h : j.val < n then ⟨j.val+1, by omega⟩ else 0
def prevCoord (j : Fin (n+1)) : Fin (n+1) :=
  if j.val = 0 then Fin.last n else ⟨j.val-1, by omega⟩
def step (f : Fin (n+1) → Fin (n+1)) (x : Site n) (μ : Axis) : Site n :=
  fun i => if i = μ then f (x i) else x i

theorem inverseStep (x : Site n) (μ : Axis) :
    step prevCoord (step nextCoord x μ) μ = x ∧
    step nextCoord (step prevCoord x μ) μ = x := by
  constructor <;> funext i <;> by_cases h : i = μ
  all_goals simp only [step, h, if_true, if_false]
  all_goals apply Fin.ext
  · by_cases g : (x μ).val < n
    · simp [prevCoord, nextCoord, g]
    · simp [prevCoord, nextCoord, g]; omega
  · by_cases g : (x μ).val = 0
    · simp [prevCoord, nextCoord, g]
    · have t : (x μ).val - 1 < n := by omega
      simp [prevCoord, nextCoord, g, t]; omega

abbrev Wrap := Axis → Q8
abbrev Twist (n : Nat) := Site n → Axis → Bool

/-- Arbitrary central link changes, including off the seams. -/
def link (w : Wrap) (z : Twist n) (x : Site n) (μ : Axis) : Q8 :=
  central (z x μ) (if x μ = Fin.last n then w μ else unitQ)

/-- XOR of the spin seam bit and the represented gauge bit. -/
def bit (w : Wrap) (z : Twist n) (x : Site n) (μ : Axis) (c : Color) : Bool :=
  decide (x μ = Fin.last n) ^^ adMinus (link w z x μ) c

theorem bitFormula (w : Wrap) (z : Twist n) (x : Site n) (μ : Axis) (c : Color) :
    bit w z x μ c = if x μ = Fin.last n then !(adMinus (w μ) c) else false := by
  by_cases h : x μ = Fin.last n <;> simp [bit, link, h, adMinus, central, unitQ]

/-- Exact criterion for a color to have trivial signed transport in this representative. -/
def cancels (w : Wrap) (c : Color) : Prop := ∀ μ, adMinus (w μ) c = true

theorem cancels_iff (w : Wrap) (z : Twist n) (c : Color) :
    cancels w c ↔ ∀ x μ, bit w z x μ c = false := by
  constructor
  · intro h x μ
    simp [bitFormula, h μ]
  · intro h μ
    simpa [bitFormula] using h (fun _ => Fin.last n) μ

structure Scalars (K : Type) where
  zero : K
  add : K → K → K
  neg : K → K
  half : K → K
  imag : K → K
  addZero : ∀ a, add a zero = a
  zeroAdd : ∀ a, add zero a = a
  addNeg : ∀ a, add a (neg a) = zero
  negZero : neg zero = zero
  negNeg : ∀ a, neg (neg a) = a
  halfZero : half zero = zero
  halfDouble : ∀ a, half (add a a) = a
  imagZero : imag zero = zero

variable (A : Scalars K)
def signed (b : Bool) (a : K) : K := if b then A.neg a else a
def null : Field K n := fun _ _ _ => A.zero
def plus (u v : Field K n) : Field K n := fun x s c => A.add (u x s c) (v x s c)
def minus (u : Field K n) : Field K n := fun x s c => A.neg (u x s c)
def halve (u : Field K n) : Field K n := fun x s c => A.half (u x s c)

/-- Forward and adjoint hops. The latter reads the link one step back. -/
def forward (w : Wrap) (z : Twist n) (μ : Axis) (v : Field K n) : Field K n :=
  fun x s c => signed A (bit w z x μ c) (v (step nextCoord x μ) s c)
def adjoint (w : Wrap) (z : Twist n) (μ : Axis) (v : Field K n) : Field K n :=
  fun x s c => let y := step prevCoord x μ
               signed A (bit w z y μ c) (v y s c)

/-- Four Euclidean chiral gamma matrices as signed monomial actions. -/
def gamma (μ : Axis) (u : Field K n) : Field K n :=
  fun x s c =>
    let v := u x
    match μ.val, s.val with
    | 0, 0 => A.neg (A.imag (v 3 c))
    | 0, 1 => A.neg (A.imag (v 2 c))
    | 0, 2 => A.imag (v 1 c)
    | 0, _ => A.imag (v 0 c)
    | 1, 0 => A.neg (v 3 c)
    | 1, 1 => v 2 c
    | 1, 2 => v 1 c
    | 1, _ => A.neg (v 0 c)
    | 2, 0 => A.neg (A.imag (v 2 c))
    | 2, 1 => A.imag (v 3 c)
    | 2, 2 => A.imag (v 0 c)
    | 2, _ => A.neg (A.imag (v 1 c))
    | _, 0 => v 2 c
    | _, 1 => v 3 c
    | _, 2 => v 0 c
    | _, _ => v 1 c

def chir (v : Field K n) : Field K n :=
  fun x s c => if s.val < 2 then v x s c else A.neg (v x s c)
def inc (w : Wrap) (z : Twist n) (μ : Axis) (v : Field K n) : Field K n :=
  let f := forward A w z μ v
  let b := adjoint A w z μ v
  let lap := plus A v (minus A (halve A (plus A f b)))
  let diff := halve A (plus A f (minus A b))
  plus A lap (gamma A μ diff)
def wilson (w : Wrap) (z : Twist n) (v : Field K n) : Field K n :=
  let d := fun μ => inc A w z μ v
  plus A (minus A v) (plus A (plus A (d 0) (d 1)) (plus A (d 2) (d 3)))
def hermitian (w : Wrap) (z : Twist n) (v : Field K n) : Field K n :=
  chir A (wilson A w z v)
def overlap (pol : Op K n → Op K n) (w : Wrap) (z : Twist n) (v : Field K n) : Field K n :=
  halve A (plus A v (chir A (pol (hermitian A w z) v)))

theorem centerInvariant (pol : Op K n → Op K n) (w : Wrap) (z z' : Twist n) :
    overlap A pol w z = overlap A pol w z' := by
  have h : bit w z = bit w z' := by funext x μ c; simp only [bitFormula]
  unfold overlap hermitian wilson inc forward adjoint
  rw [h]

/-- The only facts about spectral signs used below. In the intended application,
take σ = sign H by spectral calculus on a finite Hermitian matrix. -/
structure Spectral (H σ : Op K n) : Prop where
  adds : ∀ v u, σ (plus A v u) = plus A (σ v) (σ u)
  pos : ∀ v, H v = v → σ v = v
  neg : ∀ v, H v = minus A v → σ v = minus A v

/-- Spin/color coefficients that are constant in position. -/
abbrev Coeff (K : Type) := Spin → Color → K
def uniform (v : Coeff K) : Field K n := fun _ => v
def Supported (w : Wrap) (v : Coeff K) : Prop :=
  ∀ s c, ¬ cancels w c → v s c = A.zero

theorem hops_fixed {w : Wrap} {v : Coeff K} (hv : Supported A w v)
    (z : Twist n) (μ : Axis) :
    forward A w z μ (uniform v) = uniform v ∧
    adjoint A w z μ (uniform v) = uniform v := by
  have act (x : Site n) (s : Spin) (c : Color) :
      signed A (bit w z x μ c) (v s c) = v s c := by
    by_cases h : ∀ i : Axis, adMinus (w i) c = true
    · rw [(cancels_iff w z c).mp h x μ]; rfl
    · rw [hv s c h]
      unfold signed
      split <;> simp [A.negZero]
  constructor
  · funext x s c
    exact act x s c
  · funext x s c
    exact act (step prevCoord x μ) s c

theorem gamma_zero (μ : Axis) :
    gamma A μ (null A : Field K n) = null A := by
  funext x s c
  unfold gamma null
  dsimp only
  split <;> simp [A.imagZero, A.negZero]

theorem inc_zero {w : Wrap} {v : Coeff K} (hv : Supported A w v)
    (z : Twist n) (μ : Axis) : inc A w z μ (uniform v) = null A := by
  have hh := hops_fixed A hv z μ
  have p : halve A (plus A (uniform v : Field K n) (uniform v)) = uniform v := by
    funext x s c; exact A.halfDouble _
  have m : plus A (uniform v : Field K n) (minus A (uniform v)) = null A := by
    funext x s c; exact A.addNeg _
  have r : halve A (null A : Field K n) = null A := by
    funext x s c; exact A.halfZero
  simp only [inc, hh.1, hh.2, p, m, r, gamma_zero]
  funext x s c; exact A.addZero _

theorem wilson_neg {w : Wrap} {v : Coeff K} (hv : Supported A w v)
    (z : Twist n) : wilson A w z (uniform v) = minus A (uniform v) := by
  simp only [wilson, inc_zero A hv z]
  funext x s c
  simp only [plus, null, A.addZero]

def upper (v : Coeff K) : Coeff K := fun s c => if s.val < 2 then v s c else A.zero
def lower (v : Coeff K) : Coeff K := fun s c => if s.val < 2 then A.zero else v s c

theorem splitField (v : Coeff K) :
    (uniform v : Field K n) = plus A (uniform (upper A v)) (uniform (lower A v)) := by
  funext x s c
  by_cases h : s.val < 2 <;> simp [uniform, plus, upper, lower, h, A.zeroAdd, A.addZero]

theorem chirality {w : Wrap} {v : Coeff K} (hv : Supported A w v) (z : Twist n) :
    hermitian A w z (uniform (upper A v)) = minus A (uniform (upper A v)) ∧
    hermitian A w z (uniform (lower A v)) = uniform (lower A v) := by
  have hu : Supported A w (upper A v) := by
    intro s c h; simp [upper, hv s c h]
  have hl : Supported A w (lower A v) := by
    intro s c h; simp [lower, hv s c h]
  unfold hermitian
  rw [wilson_neg A hu z, wilson_neg A hl z]
  constructor <;> funext x s c <;> by_cases h : s.val < 2 <;>
    simp [upper, lower, chir, minus, uniform, h, A.negNeg, A.negZero]

/-- Upper and lower spins use opposite spectral signs. No cancellation of D
or division by a determinant is assumed. -/
theorem overlap_zero {w : Wrap} {v : Coeff K} {z : Twist n} {pol : Op K n → Op K n}
    (h : Spectral A (hermitian A w z) (pol (hermitian A w z)))
    (hv : Supported A w v) : overlap A pol w z (uniform v) = null A := by
  obtain ⟨hu, hl⟩ := chirality A hv z
  unfold overlap
  rw [splitField A v, h.adds, h.neg _ hu, h.pos _ hl]
  funext x s c
  by_cases g : s.val < 2 <;>
    simp [upper, lower, chir, minus, plus, halve, uniform, null, g, A.negZero,
      A.zeroAdd, A.addZero, A.addNeg, A.halfZero]

/-- I on the first two axes, J on the last two axes. -/
def IIJJ : Wrap := fun μ => if μ.val < 2 then axisQ 0 else axisQ 1
def IIII : Wrap := fun _ => axisQ 0
def IJ11 : Wrap := fun μ =>
  if μ = 0 then axisQ 0 else if μ = 1 then axisQ 1 else unitQ

theorem characters :
    (∀ c, cancels IIJJ c ↔ c = 2) ∧
    (∀ c, cancels IIII c ↔ c ≠ 0) ∧
    (∀ c, ¬ cancels IJ11 c) := by
  unfold cancels
  decide

/-- Embed a whole spin column in a given color, or two columns in colors 1,2.
The following are coordinate left inverses, so all parameters are independent. -/
def four (c : Color) (a : Spin → K) : Coeff K :=
  fun s d => if d = c then a s else A.zero
def eight (a b : Spin → K) : Coeff K :=
  fun s d => if d = 1 then a s else if d = 2 then b s else A.zero

theorem recoverFour (c : Color) (a : Spin → K) (x : Site n) :
    (fun s => uniform (four A c a) x s c) = a := by
  funext s; simp [uniform, four]

theorem recoverEight (a b : Spin → K) (x : Site n) :
    (fun s => uniform (eight A a b) x s 1) = a ∧
    (fun s => uniform (eight A a b) x s 2) = b := by
  constructor <;> funext s <;> simp [uniform, eight]

theorem four_zero {w : Wrap} {z : Twist n} {pol : Op K n → Op K n}
    (h : Spectral A (hermitian A w z) (pol (hermitian A w z)))
    {c : Color} (hc : cancels w c) (a : Spin → K) :
    overlap A pol w z (uniform (four A c a)) = null A := by
  apply overlap_zero A h
  intro s d hd
  have e : d ≠ c := by intro he; subst d; exact hd hc
  simp [four, e]

/-- One canceling color for IIJJ, giving at least four complex zero modes. -/
theorem IIJJ_zero {z : Twist n} {pol : Op K n → Op K n}
    (h : Spectral A (hermitian A IIJJ z) (pol (hermitian A IIJJ z))) (a : Spin → K) :
    overlap A pol IIJJ z (uniform (four A 2 a)) = null A :=
  four_zero A h ((characters.1 2).mpr rfl) a

/-- Two canceling colors for IIII, giving at least eight complex zero modes. -/
theorem IIII_zero {z : Twist n} {pol : Op K n → Op K n}
    (h : Spectral A (hermitian A IIII z) (pol (hermitian A IIII z))) (a b : Spin → K) :
    overlap A pol IIII z (uniform (eight A a b)) = null A := by
  apply overlap_zero A h
  intro s c hc
  have e : c = 0 := by
    by_cases h' : c = 0
    · exact h'
    exfalso
    exact hc ((characters.2.1 c).mpr h')
  simp [eight, e]

/-! ## Spectral input from a diagonalization

For R = ℝ and K = ℂ, take scale to be real scalar multiplication,
negBit r to test r < 0 on the gapped spectrum, toBasis to be the
unitary eigenbasis transform and fromBasis its inverse. The hypotheses
expose what must be supplied by the finite spectral theorem. Only the
signs at ±1 enter the zero-mode proof. -/

structure Diagonalization (R : Type) (H : Op K n) where
  toBasis : Op K n
  fromBasis : Op K n
  left : ∀ v, fromBasis (toBasis v) = v
  right : ∀ u, toBasis (fromBasis u) = u
  addCoord : ∀ v u, toBasis (plus A v u) = plus A (toBasis v) (toBasis u)
  negCoord : ∀ v, toBasis (minus A v) = minus A (toBasis v)
  negAdd : ∀ a b, A.neg (A.add a b) = A.add (A.neg a) (A.neg b)
  scale : R → K → K
  separates : ∀ a b t, scale a t = scale b t → a = b ∨ t = A.zero
  one : R
  negOne : R
  scaleOne : ∀ t, scale one t = t
  scaleNegOne : ∀ t, scale negOne t = A.neg t
  negBit : R → Bool
  posBit : negBit one = false
  minusBit : negBit negOne = true
  eigen : Field R n
  diagonal : ∀ v x s c, toBasis (H v) x s c = scale (eigen x s c) (toBasis v x s c)

variable {R : Type} {H : Op K n}

def finiteSign (B : Diagonalization A R H) : Op K n :=
  fun v => B.fromBasis (fun x s c => signed A (B.negBit (B.eigen x s c)) (B.toBasis v x s c))

theorem spectral_of_diagonal (B : Diagonalization A R H) :
    Spectral A H (finiteSign A B) := by
  have eqOfCoord {u v : Field K n} (e : B.toBasis u = B.toBasis v) : u = v := by
    exact (B.left u).symm.trans ((congrArg B.fromBasis e).trans (B.left v))
  constructor
  · intro v u
    apply eqOfCoord
    unfold finiteSign
    simp only [B.addCoord, B.right]
    funext x s c
    unfold signed plus
    cases e : B.negBit (B.eigen x s c) <;> simp [e, B.negAdd]
  · intro v h
    apply eqOfCoord
    unfold finiteSign
    rw [B.right]
    funext x s c
    have e := B.diagonal v x s c
    rw [h] at e
    rcases B.separates _ B.one _ (e.symm.trans (B.scaleOne _).symm) with r|r
    · simp [signed, r, B.posBit]
    · simp [signed, r, A.negZero]
  · intro v h
    apply eqOfCoord
    unfold finiteSign
    rw [B.right, B.negCoord]
    funext x s c
    have e := B.diagonal v x s c
    rw [h, B.negCoord] at e
    rcases B.separates _ B.negOne _ (e.symm.trans (B.scaleNegOne _).symm) with r|r
    · simp [signed, minus, r, B.minusBit]
    · simp [signed, minus, r, A.negZero]

/-- A diagonalization witness alone suffices for the finiteSign instance. -/
theorem kernel_of_diagonal {w : Wrap} {z : Twist n} {v : Coeff K}
    (B : Diagonalization A R (hermitian A w z)) (hv : Supported A w v) :
    halve A (plus A (uniform v) (chir A (finiteSign A B (uniform v)))) = null A :=
  overlap_zero A (pol := fun _ => finiteSign A B) (spectral_of_diagonal A B) hv

#print axioms spectral_of_diagonal
#print axioms kernel_of_diagonal

#print axioms inverseLaw
#print axioms conjugation
#print axioms inverseStep
#print axioms bitFormula
#print axioms cancels_iff
#print axioms centerInvariant
#print axioms hops_fixed
#print axioms gamma_zero
#print axioms inc_zero
#print axioms wilson_neg
#print axioms splitField
#print axioms chirality
#print axioms overlap_zero
#print axioms characters
#print axioms recoverFour
#print axioms recoverEight
#print axioms four_zero
#print axioms IIJJ_zero
#print axioms IIII_zero

end FlatOperator
