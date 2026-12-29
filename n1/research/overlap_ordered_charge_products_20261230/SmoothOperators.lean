import GoT.Defs
import GraphRate

/-!
# The actual domain, weights and two chiralities of the theory interface

No gap axiom, spectral gap theorem or unique-vacuum assumption is used.
-/
noncomputable section
open Filter
namespace LocalCharge

open GoT

/-- Use the original powers of one plus the Hamiltonian, including power zero. -/
def graph (T : Theory) : Gauge T.U.smooth where
  p k v := ‖(T.U.energy k v : T.H)‖
  nonneg _ _ := norm_nonneg _
  zero k := by simp
  add k v w := by simpa using norm_add_le (T.U.energy k v : T.H) (T.U.energy k w : T.H)
  scalar k c v := by simp [norm_smul]

abbrev Row := Bool × Fin 2

def charge (T : Theory) (q : Row) : Module.End ℂ T.U.smooth :=
  if q.1 then T.Qb q.2 else T.Q q.2

def vary (T : Theory) (q : Row) : Module.End ℂ T.L :=
  if q.1 then T.δb q.2 else T.δ q.2

/-- Exactly the fixed-field estimate, annihilation and single-insertion
variation used here. No short-distance, spectral gap or uniqueness premise. -/
structure Rules (T : Theory) : Prop where
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (g : Test) v,
    ‖(T.U.energy k (T.field V g v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) g * ‖(T.U.energy (k + N) v : T.H)‖
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  variation : ∀ α V (g : Test), T.Q α * T.field V g - T.field (T.par V) g * T.Q α =
    T.field (T.δ α V) g ∧ T.Qb α * T.field V g - T.field (T.par V) g * T.Qb α =
      T.field (T.δb α V) g

theorem rules_of_sym {T : Theory} (h : SYM T) : Rules T :=
  ⟨h.field_bound,h.charge_vacuum,h.variation⟩

theorem row_vacuum {T : Theory} (h : Rules T) (q : Row) : charge T q T.Ω = 0 := by
  unfold charge
  split
  · exact (h.charge_vacuum _).2
  · exact (h.charge_vacuum _).1

theorem row_shift {T : Theory} (h : Rules T) (q : Row) (V : T.L) (g : Test) :
    charge T q * T.field V g = T.field (vary T q V) g + T.field (T.par V) g * charge T q := by
  rw [← sub_eq_iff_eq_add]
  unfold charge vary
  split
  · exact (h.variation _ V g).2
  · exact (h.variation _ V g).1

#print axioms LocalCharge.graph
#print axioms LocalCharge.Row
#print axioms LocalCharge.charge
#print axioms LocalCharge.vary
#print axioms LocalCharge.Rules
#print axioms LocalCharge.rules_of_sym
#print axioms LocalCharge.row_vacuum
#print axioms LocalCharge.row_shift
end LocalCharge
