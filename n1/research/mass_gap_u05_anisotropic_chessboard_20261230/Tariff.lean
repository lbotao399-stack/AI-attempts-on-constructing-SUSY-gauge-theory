import StripBound.OneMark
import StripBound.Padding

/-! The cost of one occupied temporal strip. Only the chosen transverse cell is charged. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
variable {s κ : ℝ} {G K : ℕ} {p : Mark} {A' : Finset Label}
variable {b₀ : Board D A' ℓ i 𝒰} {P : Budget D A}
def unitPrice (P : Budget D A) (s B κ : ℝ) :=
  P.C / κ^P.K * B * (1 + oneMark P.C s B)

def stripPrice (P : Budget D A) (ℓ s B κ : ℝ) (n : ℕ) :=
  Real.exp (P.C*ℓ*s^3) * (unitPrice P s B κ)^n

theorem fee_base (P : Budget D A) (hκ : 0 < κ) (k : κ ≤ 1) (b : 1 ≤ B) :
    1 ≤ P.C / κ^P.K * B :=
  one_le_mul_of_one_le_of_one_le (one_le_div (by positivity) |>.mpr
    ((pow_le_one₀ hκ.le k).trans P.large)) b

theorem unit_large (P : Budget D A) (s : ℝ) (hκ : 0 < κ) (k : κ ≤ 1) (b : 1 ≤ B) :
    1 ≤ unitPrice P s B κ := by
  have c := P.large
  exact one_le_mul_of_one_le_of_one_le (fee_base P hκ k b)
    (le_add_of_nonneg_right (by unfold oneMark;positivity))

theorem roomCopies (g : Room A D.a₀ s κ P.r B t ℓ w) (y : Width D.a₀ (tr.side i) s G)
    (hκ : 0 < κ) (k : κ ≤ 1) (b : 1 ≤ B) (p : LocalPrice D A P.C P.K P.r i 𝒰)
    (r : Rules A D.a₀ (tr.side i) D.θ (sizeAt D i 𝒰))
    (q : Width D.a₀ (tr.side i) ℓ H) (hu : u.Sublist w) :
    Copies D.θ 0 ℓ (tr.side i) H (sizeAt D i 𝒰) (slide 0 (-t) u)
      (Real.exp (P.C*ℓ*s^3) * (P.C / κ^P.K * B)^w.length) := by
  have c := fee_base P hκ k b
  have cp := zero_lt_one.trans_le c
  have a := g.subword hu
  have sp : InAxes transverseAxes s κ u := a.space.widen le_rfl k
  have m := temporal_copies r q y hκ cp (p hκ k (zero_le_one.trans b))
    (a.canonical y k) (a.test.slide_by 0 (-t)) (sp.earlier (-t))
  rw [slide,List.length_map] at m
  exact m.increase (by positivity) (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ c hu.length_le) (Real.exp_pos _).le)

theorem pay_strip (g : Room A D.a₀ s κ P.r B t ℓ w) (y : Width D.a₀ (tr.side i) s G)
    (hh : 0 < D.a₀) (hκ : 0 < κ) (k : κ ≤ 1) (b : 1 ≤ B)
    (p : LocalPrice D A P.C P.K P.r i 𝒰) (sub : A ⊆ A') (gap : b₀.gap ≤ κ)
    (l : -(tr.side i/2) ≤ t) (e : t+ℓ ≤ tr.side i/2) :
    Laid b₀ t 1 w (stripPrice P ℓ s B κ w.length) := by
  have r := b₀.rules.restrict sub P.family.close
  have c := zero_lt_one.trans_le (fee_base P hκ k b)
  refine Laid.single gap sub (g.slab y k)
    (C := Real.exp (P.C*ℓ*s^3) * (P.C / κ^P.K * B)^w.length)
    (by positivity) (fun u hu => roomCopies g y hκ k b p r b₀.width hu) ?_
  have p₁ : Charge A (sizeAt D i 𝒰) (tr.side i) 1 P.r B P.C (P.C*B) := by
    simpa using p zero_lt_one le_rfl (zero_le_one.trans b)
  have z := toll_le r (fun q hq => one_mark r y hh hκ k (zero_lt_one.trans_le P.large)
    (zero_lt_one.trans_le b) p₁ g l e (p := q) hq)
  rw [stripPrice,unitPrice,mul_pow (_*B),← mul_assoc]
  exact mul_le_mul_of_nonneg_left z (by positivity)

#print axioms StripBound.unitPrice
#print axioms StripBound.stripPrice
#print axioms StripBound.fee_base
#print axioms StripBound.unit_large
#print axioms StripBound.roomCopies
#print axioms StripBound.pay_strip

end StripBound
end
