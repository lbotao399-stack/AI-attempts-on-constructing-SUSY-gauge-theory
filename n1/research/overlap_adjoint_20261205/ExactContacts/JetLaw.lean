import ExactContacts.JetLinear

/-!
# Derivative law modulo the order of the test derivatives

Collect before checking the signed insertion. In particular this
law is invariant under changing the order of the derivative slots.
All three maps used to enforce the contact identity preserve it.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap TotalJets
namespace ExactContacts.Jet

variable {tr : Trajectory} {R T : Renormalization tr}

def Regular (R : Renormalization tr) := Compatible (packed R)

theorem sorted_row (J : ℕ → Renormalization tr) (b : Seeds J) :
    packed (averaged (completion J b)) = completion J b :=
  eq_ren fun i N V γ => DFunLike.congr_fun (collect_spread (sorted_all J b V i N)) γ

theorem regular_extension (J : ℕ → Renormalization tr) (b : Seeds J) :
    Regular (averaged (completion J b)) := by
  rw [Regular,sorted_row]
  exact (extension J b).1

theorem packed_action {A : ℕ → ℕ → Module.End ℂ Raw}
    (t : ∀ V, Acts A (fam R V) (fam T V)) (V : Label) :
    Acts A (fam (packed R) V) (fam (packed T) V) := by
  intro i N γ
  change A i N ((packed R).ren i N V γ) = (packed T).ren i N V γ
  by_cases e : sort γ = γ
  · rw [← e,packed_row,packed_row,map_sum]
    exact Finset.sum_congr rfl fun δ _ => t V i N δ
  rw [packed_zero _ _ _ _ e,packed_zero _ _ _ _ e,map_zero]

theorem Regular.linear (r : Regular R) {A : ℕ → ℕ → Module.End ℂ Raw}
    (t : ∀ V, Acts A (fam R V) (fam T V)) : Regular T :=
  transfer r (packed_action t)

theorem Regular.chosen (r : Regular R) : Regular (ExactContacts.chosen R) :=
  r.linear (A:=fun _ _ => chooseRows) (fun _ _ _ _ => rfl)

theorem Regular.screened (r : Regular R) (m : ℕ → ℕ → ℕ) :
    Regular (ExactContacts.screened m R) :=
  r.linear (A:=fun i N => screen (m i N)) (fun _ _ _ _ => rfl)

theorem Regular.ordinary (r : Regular R) : Regular (ExactContacts.ordinary R) :=
  r.linear (A:=fun _ N => plainAt (tr.a N)) (fun V i N γ => (ordinary_row R i N V γ).symm)

theorem Regular.rows (r : Regular R) (a : Box tr) : Regular (a.rows R) :=
  r.chosen.screened _

theorem Regular.at_zero (r : Regular R) : Regular (LatticeDag.Ordered.atZero R) :=
  fun μ V => r μ V

end ExactContacts.Jet
