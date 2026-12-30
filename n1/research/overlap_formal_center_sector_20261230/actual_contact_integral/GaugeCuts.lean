import GaugeContact

/-! A filter fixed in mass can vary discontinuously in the gauge field.
This statement acts on the input covectors, without choosing any eigenbasis.
A general mass-dependent filter is a genuinely different operation. -/
set_option autoImplicit false
noncomputable section
open Contact1655 Actual1655
open scoped Polynomial
namespace Gauge1655
variable {Ω I R : Type} {G : IntGood Ω} [Fintype I] [LinearOrder I]
    (d : Data G I R)

/-- Includes a fixed bounded measurable spectral projector acting on a
probe. Each probe may choose a different projector, including identity.
This definition changes the probes before equations and subtraction. -/
def filtered (Q : Ω → R → Mat I)
    (h : ∀ r i j, G.good (fun x => Q x r i j)) : Data G I R where
  C := d.C
  D := d.D
  inv := d.inv
  skew := d.skew
  start := d.start
  entries := d.entries
  probe x r := row (d.probe x r) (Q x r)
  probes r j := goodSum G Finset.univ _ fun i _ => G.mul (d.probes r i) (h r i j)

theorem integrateFiltered (Q : Ω → R → Mat I) (h : ∀ r i j, G.good (fun x => Q x r i j))
    (e : Frame I) (u v : ℂ) (es os : List R) (w : Ω → ℂ) (hw : G.good w) :
    ∃ P, Law (filtered d Q h) e u v es os w P :=
  integrateContact _ _ _ _ _ _ _ hw

/-- An allowed fixed source with nonzero value at a given mass can be
destroyed by an extra one-point gate in mass. Even a bounded Borel gate
does not by itself preserve polynomiality. -/
theorem massGate (z : ℂ) (f : ℂ → ℂ) (nz : f z ≠ 0) :
    ¬ ∃ p : ℂ[X], ∀ m, p.eval m = if m = z then f m else 0 := by
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  rintro ⟨p,hp⟩
  have he : (Polynomial.X - Polynomial.C z) * p = 0 := by
    apply Polynomial.funext
    intro m
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,hp,Polynomial.eval_zero]
    split
    · rename_i h
      rw [h,sub_self,zero_mul]
    · exact mul_zero _
  have hx : Polynomial.X - Polynomial.C z ≠ 0 := by
    intro h
    have hh := congrArg (fun p : ℂ[X] => p.coeff 1) h
    simp at hh
  rw [(mul_eq_zero.mp he).resolve_left hx] at hp
  exact nz (by simpa using (hp z).symm)

end Gauge1655
