import ChargeLimit.ContactCoincident
import ChargeLimit.ContactDoublet
import ChargeLimit.AxialWindow

/-! The unaltered target and the equivariant contact completion agree
on every ordered test. At two upper components the entire difference
is an explicit positive measure on the diagonal. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Ordered
open scoped ComplexOrder

variable {c : SU2 → ℝ}

theorem diagonal_formula (hc : IsCutoff c) (hw : IndexWindow N c)
    (a β : ℝ) (i k : Fin 4) (f : Points 2 → ℂ) :
    latticeCorrelation (N:=N) a β c 1 (doublet i k) f =
      ∑ x : Lattice N, (a : ℂ)^8 * f (fun _ => position a x) *
        (measured β c x i k : ℂ) := by
  symm
  let e : Lattice N → Fin 2 → Lattice N := fun x _ => x
  have hi : Function.Injective e := fun _ _ h => congrFun h 0
  unfold latticeCorrelation
  refine Fintype.sum_of_injective e hi _ _ ?_ ?_
  · intro y hy
    have he := doublet_zero hw β i k (injective_or_constant y hy)
    change _ * expectation β c (letters 1 (doublet i k) y) = _
    rw [he,mul_zero]
  intro x
  change _ = (a:ℂ)^8 * f (fun _ => position a x) *
    expectation β c (letters 1 (doublet i k) (fun _ => x))
  rw [doublet_repeated,coincident_eq hc hw]

theorem literal_positive (hc : IsCutoff c) (hw : IndexWindow N c)
    {a : ℝ} (ha : 0 < a) (β : ℝ) {i k : Fin 4} (hne : i ≠ k)
    {f : Points 2 → ℂ} (hn : ∀ x : Lattice N, 0 ≤ f (fun _ => position a x))
    (hp : ∃ x : Lattice N, 0 < f (fun _ => position a x)) :
    0 < latticeCorrelation (N:=N) a β c 1 (doublet i k) f := by
  rw [diagonal_formula hc hw]
  have e : 0 < (a:ℂ)^8 := by exact_mod_cast pow_pos ha 8
  have h (x : Lattice N) : 0 < (measured β c x i k : ℂ) := by
    exact_mod_cast measured_pos hc β x hne
  obtain ⟨x,hx⟩ := hp
  exact Finset.sum_pos' (fun y _ => mul_nonneg (mul_nonneg e.le (hn y)) (h y).le)
    ⟨x,Finset.mem_univ _,mul_pos (mul_pos e hx) (h x)⟩

theorem distinct_extensions :
    ∃ (B : ℕ+) (c : SU2 → ℝ), IsCutoff c ∧ ∀ M : ℕ+, ∀ a : ℝ, 0 < a →
      ∀ β : ℝ, ∀ i k : Fin 4, i ≠ k →
        hierarchy (M*2*B) a β c 1 (doublet i k) (fun _ => 1) = 0 ∧
        0 < latticeCorrelation (N:=M*2*B) a β c 1 (doublet i k) (fun _ => 1) := by
  obtain ⟨B,c,hc,hw⟩ := uniform_window
  refine ⟨B,c,hc,fun M a ha β i k hne => ⟨completed_zero (hw M) a β i k _,
    literal_positive hc (hw M) ha β hne (fun _ => zero_le_one) ⟨0,zero_lt_one⟩⟩⟩

end ChargeLimit.Contact
