import ChargeLimit.PlaquetteClassification
import ChargeLimit.ContactTune

/-! The twelve canonical labels for one Weyl sector are actual
independent output rows in Paper.Field. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}

def canonical (s : Bool) (m : Mode) := slot s (m,true)

lemma canonical_injective (s : Bool) : Function.Injective (canonical s) :=
  fun _ _ h => (Prod.mk.inj (slot_injective s h)).1

lemma canonical_odd (s : Bool) (m : Mode) : (canonical s m).fermionic := trivial

lemma twelve : Fintype.card Mode = 12 := by
  rw [Fintype.card_prod,Haar.six,Fintype.card_fin]

lemma canonical_phase (s : Bool) (i j : Fin 4) (a : Fin 2) :
    phase (.strength i j (spin s a)) = if s then Complex.I else -Complex.I := by
  cases s <;> fin_cases a <;> simp [phase,spin]

lemma eigen {Z : MatrixZ} {m : Mode} (h : Chiral Z (canonical s m) s) :
    EigenRow Z (canonical s m) := by
  intro l hl
  obtain ⟨i,j,a,rfl⟩ := h l hl
  exact (canonical_phase s i j a).trans (canonical_phase s _ _ m.2).symm

theorem complete_vanishes {Z : MatrixZ} (hw : IndexWindow N c) (a β : ℝ)
    (hz : ∀ m, Chiral Z (canonical s m) s) (i j : Mode) (f : Points 2 → ℂ) :
    hierarchy N a β c Z ![canonical s i,canonical s j] f = 0 := by
  apply selection hw
  · intro k
    fin_cases k
    · exact eigen (hz i)
    exact eigen (hz j)
  rw [Fin.prod_univ_two]
  change phase (.strength _ _ (spin s i.2)) * phase (.strength _ _ (spin s j.2)) ≠ 1
  rw [canonical_phase,canonical_phase]
  cases s <;> norm_num [Complex.I_mul_I]

end ChargeLimit.Plaquette
