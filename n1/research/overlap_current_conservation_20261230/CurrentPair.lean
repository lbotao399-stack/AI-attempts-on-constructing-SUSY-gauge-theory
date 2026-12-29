import ChargePair

/-!
# Supercurrent divergence in terms of the axial divergence and the improvement
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem pair_add (T : Theory) (X Y : Fin 2 → Fin 2 → T.L) :
    pair T (fun b c => X b c + Y b c) = pair T X + pair T Y := by
  unfold pair
  simp only [map_add]
  abel

theorem current_pair (s : Seed T) (a : Fin 2) :
    (2 : ℂ) • ∑ μ, T.der μ (T.J μ a) =
      (2 : ℂ) • T.δ a T.divR + (4 * T.r / 3) • wedge T a := by
  have axial (b c : Fin 2) :
      T.bi (fun μ => T.J μ a) b c = T.δ a (T.bi T.R b c) +
        (4 * T.r / 3 * eps a b) • T.lamb c := by rw [s.δR, sub_add_cancel]
  have eq : T.bi (fun μ => T.J μ a) =
      fun b c => T.δ a (T.bi T.R b c) + (4 * T.r / 3 * eps a b) • T.lamb c :=
    funext fun b => funext fun c => axial b c
  rw [← contract T (fun μ => T.J μ a)]
  change pair T (T.bi (fun μ => T.J μ a)) = _
  rw [eq, pair_add, axial_pair s, correction]

#print axioms CurrentBalance.pair_add
#print axioms CurrentBalance.current_pair
end CurrentBalance
