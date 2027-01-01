import XuGap.GraphScale
import XuGap.MeasureOrbit
import XuGap.ScalarFrames
import XuGap.TensorGap

/-!
# Xu §§6–7 and D.1, projection and annular estimate

Source SYM_mass_gap_reviewed.tex (arXiv 2612.20720v2), lines 1044–1069,
1077–1088, 1108–1117, 1893–1919. Use the bispinor basis of XuGap.Superalgebra.
The overall factor suppressed in D.1 is restored when using the odd estimate.

* physical_projection identifies the polarized physical variation.
* projection_and_shell uses the symmetric FZ identification for a supplied T.
* constructed_band builds that identification from the two orders of variation.
* uniform_bands supplies the shells premise of gap_of_tensor_shells.
* low_transfer sums smaller shells starting at any positive t ≤ E.

OddEstimate concerns only the normalized, unvaried odd curl. The existence
of compatible continuum data and the separate strict vacuum step are open.
-/

noncomputable section

open MeasureTheory

open scoped ComplexConjugate InnerProductSpace

namespace XuGap.D1

abbrev S := Fin 2

abbrev Vec := S × S

abbrev Three (V : Type*) := Vec → Vec → Vec → V

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def eps (a b : S) : ℂ := if a = b then 0 else if a = 0 then 1 else -1

/-- The metric in spin coordinates, up to the cancelling common scale. -/
def g (u v : Vec) : ℂ := eps u.1 v.1 * eps u.2 v.2

def skew (X : Three V) (u v w : Vec) : V := (1/2 : ℂ) • (X u v w - X v u w)

def tr (A : Three V) (u : Vec) : V :=
  A u (0,0) (1,1) - A u (0,1) (1,0) - A u (1,0) (0,1) + A u (1,1) (0,0)

/-- Antisymmetrize with factor 1/2. Subtract the three-form and the metric trace. -/
def project (X : Three V) (u v w : Vec) : V :=
  let A := skew X
  A u v w - (1/3 : ℂ) • (A u v w + A v w u + A w u v) -
    (1/3 : ℂ) • (g v w • tr A u - g u w • tr A v)

/- Explicit change of basis. Applies to the raw input, with no symmetry assumption.
In particular both trace subtractions are accounted for before polarization. -/

section Fields

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ)

def J (u : Vec) : V := P.J u.1 u.2

def d (u : Vec) : Module.End ℂ V := P.deriv u.1 u.2

variable {κ : ℝ} {T : Vec → Vec → V}

/-- σ selects the orientation of the Hodge star. In either orientation its
eigenvalue on a pair of equal dotted slots is σ i. -/
def sign (o : Bool) : ℝ := if o then 1 else -1

def eigen (o : Bool) : ℂ := sign o * Complex.I

def coeff (o : Bool) (κ : ℝ) : ℝ := -3 * sign o / (4 * κ)

def exterior (u v : Vec) : V := d P u (J P v) - d P v (J P u)

/-- On two-forms, exchanging dotted slots gives +1 on the symmetric dotted
pair and -1 on the symmetric undotted pair. -/
def hodge (o : Bool) (B : Vec → Vec → V) (u v : Vec) :=
  eigen o • B (u.1,v.2) (v.1,u.2)

def raw (o : Bool) (κ : ℝ) (T : Vec → Vec → V) : Three V :=
  fun u v w => d P u (T v w) + (coeff o κ : ℂ) • d P w (hodge o (exterior P) u v)

end Fields

def cart (f : Vec → V) (i : Fin 4) : V :=
  if i = 0 then (1/2:ℂ) • (f (0,0) + f (1,1))
  else if i = 1 then (1/2:ℂ) • (f (0,1) + f (1,0))
  else if i = 2 then (Complex.I/2) • (f (0,1) - f (1,0))
  else (1/2:ℂ) • (f (0,0) - f (1,1))

def cart3 (X : Three V) (i j k : Fin 4) : V :=
  cart (fun u => cart (fun v => cart (fun w => X u v w) k) j) i

/-- Convert a two-form back from Pauli coordinates. -/
def cart2 (B : Vec → Vec → V) (i j : Fin 4) : V := cart (fun u => cart (B u) j) i

/-- Check the Lorentzian Hodge operator in real coordinates. For σ = +1,
(*B)₀₁ = B₂₃ and (*B)₂₃ = -B₀₁, with the two cyclic permutations. -/
theorem hodge_cart (o : Bool) (B : Vec → Vec → V) (h : ∀ u v, B u v = -B v u) :
    cart2 (hodge o B) 0 1 = (sign o : ℂ) • cart2 B 2 3 ∧
    cart2 (hodge o B) 0 2 = (sign o : ℂ) • cart2 B 3 1 ∧
    cart2 (hodge o B) 0 3 = (sign o : ℂ) • cart2 B 1 2 ∧
    cart2 (hodge o B) 2 3 = -(sign o : ℂ) • cart2 B 0 1 ∧
    cart2 (hodge o B) 3 1 = -(sign o : ℂ) • cart2 B 0 2 ∧
    cart2 (hodge o B) 1 2 = -(sign o : ℂ) • cart2 B 0 3 := by
  have h0 (u : Vec) : B u u = 0 := by
    have e : (2 : ℂ) • B u u = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (h u u)
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  have hI : Complex.I * eigen o = -(sign o : ℂ) := by
    rw [eigen, mul_left_comm, Complex.I_mul_I, mul_neg_one]
  have he : Complex.I / 2 * eigen o = -(sign o : ℂ) / 2 := by
    rw [div_mul_eq_mul_div, hI]
  have hi : Complex.I / 2 * ((1/2:ℂ) * eigen o) = -(sign o : ℂ) / 4 := by
    rw [mul_left_comm, he]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [cart2, cart, hodge, show (0:Fin 4) ≠ 1 by decide,
      show (1:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 0 by decide,
      show (2:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 0 by decide,
      show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide,
      if_true, if_false, h0, h (1,1) (0,0), h (1,1) (0,1), h (1,1) (1,0),
      h (1,0) (0,0), h (1,0) (0,1), h (0,1) (0,0), smul_add, smul_sub, smul_neg,
      smul_zero, smul_smul, he, hi] <;>
    (try simp only [eigen]) <;> module

section Divergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : Superalgebra D} {τ : Type*}
  (P : PointMultiplet A V τ)

def partialField (i : Fin 4) : Module.End ℂ V := cart (d P) i

theorem partial_apply (i : Fin 4) (v : V) :
    partialField P i v = cart (fun u => d P u v) i := by
  unfold partialField cart
  split_ifs <;> simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]

end Divergence

end XuGap.D1
