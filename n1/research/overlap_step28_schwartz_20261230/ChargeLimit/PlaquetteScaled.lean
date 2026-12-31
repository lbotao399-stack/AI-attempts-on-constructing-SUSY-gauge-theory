import ChargeLimit.PlaquetteTranslate
import ChargeLimit.ContactScale

/-! Exact torus formula for all the entries on either chiral subspace. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {α γ : Fin 4}

def response (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (z : ℂ) : Matrix Face Face ℂ :=
  Matrix.of fun p q => z^2 * (a:ℂ)^4 * (block N β c p q : ℂ)

theorem tori (hc : IsCutoff c) (hw : IndexWindow N c) (h : Same α γ)
    (a β : ℝ) (p q : Face) (f : Points 2 → ℂ) :
    latticeCorrelation (N:=N) a β c 1 (labels p q α γ) f =
      ((a:ℂ)^4 * (block N β c p q : ℂ) * -chargeConj γ α) *
      (∑ x : Lattice N, (a:ℂ)^4 * f (fun _ => position a x)) := by
  symm
  rw [Finset.mul_sum]
  let e : Lattice N → Fin 2 → Lattice N := fun x _ => x
  have hi : Function.Injective e := fun _ _ he => congrFun he 0
  unfold latticeCorrelation
  refine Fintype.sum_of_injective e hi _ _ ?_ ?_
  · intro y hy
    have he : y 0 ≠ y 1 := (injective_or_constant y hy).ne (by decide)
    change _ * expectation β c (letters 1 (labels p q α γ) y) = _
    rw [letters_pair,expectation_pair hc hw β h,gram_offsite β c (p:=(y 0,p)) (q:=(y 1,q)) he]
    simp
  intro x
  change _ = (a:ℂ)^8 * f (fun _ => position a x) *
    expectation β c (letters 1 (labels p q α γ) (fun _ => x))
  rw [letters_pair,expectation_pair hc hw β h,constant hc hw]
  ring

theorem scaled (hc : IsCutoff c) (hw : IndexWindow N c) (h : Same α γ)
    (a β : ℝ) (z : ℂ) (p q : Face) (f : 𝓢(Points 2,ℂ)) :
    latticeCorrelation (N:=N) a β c (z • (1:MatrixZ)) (labels p q α γ) f =
      (response N a β c z p q * -chargeConj γ α) *
      Cubes.quadrature N a (Cubes.diagonal f) := by
  rw [homogeneous,tori hc hw h,response,Matrix.of_apply]
  have he : Cubes.quadrature N a (Cubes.diagonal f) =
      ∑ x : Lattice N, (a:ℂ)^4 * f (fun _ => position a x) := by
    exact (Equiv.funUnique (Fin 1) (Lattice N)).sum_comp
      (fun x => (a:ℂ)^4 * f (fun _ => position a x))
  rw [he]
  ring

end ChargeLimit.Plaquette
