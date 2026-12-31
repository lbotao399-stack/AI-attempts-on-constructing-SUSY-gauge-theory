/-!
# Signed bare-mass estimates for the original Wilson--Majorana block

Issue #138, C15, input d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a.
Scalar consequences of the one-stage energy estimate, tested with Lean 4.36.0.
The scalar variables range over a linearly ordered field of characteristic
zero. The physical Poincaré, Pfaffian and gauge-orbit estimates are proved in
the accompanying note and enter the lemmas through their stated hypotheses.
-/

namespace SignedMassWindow
open Std Lean.Grind

variable {R : Type} [Field R] [IsCharP R 0] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Fine norm in terms of the positive part of the exact Schur energy. -/
theorem poincare_norm_control (n L Q P E v s g : R)
    (hL : 0 ≤ L) (hLG : L ≤ 1/g) (hP : 2*P = 1/g)
    (hpoincare : n ≤ L*Q + P*E) (hQ : Q ≤ 2*v + s^2) :
    n ≤ 2*L*v + (1/g)*(s^2 + E/2) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hQ hL
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hLG
    (OrderedRing.sq_nonneg (a := s))
  have h3 := congrArg (fun t : R => t*E) hP
  grind

omit [IsCharP R 0] in
/-- Move the negative mass contribution to the left before orbit averaging. -/
theorem shifted_schur_energy (n L v g y x H : R) (hx : 0 ≤ x)
    (hN : n ≤ 2*L*v + (1/g)*y) (hH : H = y - x*n) :
    (1 - x/g)*y ≤ H + 2*L*x*v := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hN hx
  grind

/-- Budget giving the positive scalar body margin and half the orbit gap. -/
theorem one_stage_signed_window (g L h x : R)
    (hg : 0 < g) (hL : 0 < L) (hh : 0 < h)
    (hbudget : (4*L + 2*h/g)*x ≤ h) :
    x < g ∧ h/2 ≤ (1 - x/g)*h - 2*L*x := by
  have hinv : 0 < g⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hg
  have hprod := OrderedRing.mul_pos hh hinv
  have hcoeff : 0 ≤ 4*L + 2*h/g := by grind
  have hLg := OrderedRing.mul_pos hL hg
  have hcancel : 2*h/g*g = 2*h := Field.div_mul_cancel (by grind)
  constructor
  · apply Classical.byContradiction
    intro hn
    have hle : g ≤ x := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hle hcoeff
    grind
  · grind

/-- Perturbation cost below the magnitude of a negative test direction. -/
theorem negative_direction (e B sigma x : R) (hx : 0 ≤ x)
    (hflat : 32*B*sigma^2 ≤ x) (hmass : 32*B*x ≤ 1)
    (htest : e ≤ 2*B*sigma^2 + 2*B*x^2 - x/4) :
    e ≤ -x/8 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right hmass hx
  grind

/-- One-sided consequences of the disk remainder bounds on the real axis.
Here ΔZ and ΔA are the scalar body and a unit-direction raw quadratic
remainder, respectively. Only their lower bounds are needed. -/
theorem raw_cofactor_margins (F K s a₀ r u ΔZ ΔA : R)
    (hu : s ≤ u) (hF : 4*F*r ≤ s) (hK : 4*K*r ≤ a₀)
    (hZ : -(2*F*r) ≤ ΔZ) (hA : -(2*K*r) ≤ ΔA) :
    s/2 ≤ u + ΔZ ∧ a₀/2 ≤ a₀ + ΔA := by
  constructor <;> grind

/-- At a symmetric terminal field, conjugation by an involution leaves any
commuting operator fixed. For the generated operator, the hand proof supplies
the adjoint relation and commutation, with J the chiral involution. -/
theorem adjoint_eq_of_commuting_involution {V : Type u} (D Ddag J : V → V)
    (hadj : Ddag = J ∘ D ∘ J) (hcomm : D ∘ J = J ∘ D)
    (hinv : J ∘ J = id) : Ddag = D := by
  funext u
  have hc : D (J u) = J (D u) := congrFun hcomm u
  have hi : J (J (D u)) = D u := congrFun hinv (D u)
  rw [hadj]
  change J (D (J u)) = D u
  rw [hc, hi]

/-- Successor of a site of the thermal circle. The lemmas assume `t < n`. -/
def nextTime (n t : Nat) : Nat := if t + 1 = n then 0 else t + 1

/-- Exponent of the terminal twist on the positive temporal bond out of `t`. -/
def seamExponent (n t : Nat) : Int := if t + 1 = n then 1 else 0

/-- Exponent of the site correction accompanying temporal inversion. -/
def inversionGaugeExponent (t : Nat) : Int := if t = 0 then 0 else 1

/-- Under translation the pulled seam sits on the penultimate bond, and the
site gauge with exponent `seamExponent` restores the original twist. -/
theorem twisted_translation_restores_seam (n t : Nat) (hn : 3 ≤ n) (ht : t < n) :
    nextTime n t < n ∧
    seamExponent n (nextTime n t) = (if t + 2 = n then (1 : Int) else 0) ∧
    seamExponent n t + (if t + 2 = n then (1 : Int) else 0)
      - seamExponent n (nextTime n t) = seamExponent n t := by
  unfold nextTime seamExponent
  grind

/-- Under inversion the reversed seam contributes -1 at the initial slice.
A flat center sheet adds 2 there. The indicated site gauge then restores
the original positive seam on every temporal bond of the circle. -/
theorem twisted_inversion_restores_seam (n t : Nat) (hn : 3 ≤ n) (ht : t < n) :
    nextTime n t < n ∧
    inversionGaugeExponent t + (if t = 0 then (-1 : Int) else 0)
      + (if t = 0 then (2 : Int) else 0)
      - inversionGaugeExponent (nextTime n t) = seamExponent n t := by
  unfold inversionGaugeExponent nextTime seamExponent
  grind

#print axioms poincare_norm_control
#print axioms shifted_schur_energy
#print axioms one_stage_signed_window
#print axioms negative_direction
#print axioms raw_cofactor_margins
#print axioms adjoint_eq_of_commuting_involution
#print axioms twisted_translation_restores_seam
#print axioms twisted_inversion_restores_seam

end SignedMassWindow
