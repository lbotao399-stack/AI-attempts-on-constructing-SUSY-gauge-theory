import TargetBareClover.Orbit

/-! The wave matrix projectors in the native indexing. They act on rows only, including the signs on diagonal and swapped labels. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open scoped Classical

abbrev Wave := Matrix Field Field ℂ

def byParity (Z : Wave) (l k : Field) : ℂ :=
  if l.fermionic ↔ k.fermionic then Z l k else 0

def wave (Z : Wave) : Wave :=
  Matrix.of fun l k =>
    match l with
    | .bilinear b => byParity Z (.bilinear b) k
    | .strength i j α => (byParity Z (.strength i j α) k -
        byParity Z (.strength j i α) k) / 2

theorem wave_block (Z : Wave) (l k : Field)
    (h : ¬(l.fermionic ↔ k.fermionic)) : wave Z l k = 0 := by
  cases l with
  | bilinear b => exact if_neg h
  | strength i j α =>
    have d : ¬(Field.fermionic (.strength j i α) ↔ k.fermionic) := h
    simp only [wave,Matrix.of_apply,byParity,if_neg h,if_neg d,sub_self,zero_div]

theorem wave_swap (Z : Wave) (i j α : Fin 4) (k : Field) :
    wave Z (.strength i j α) k = -wave Z (.strength j i α) k := by
  simp only [wave,Matrix.of_apply]
  ring

theorem wave_fixed (Z : Wave)
    (p : ∀ l k, ¬(l.fermionic ↔ k.fermionic) → Z l k = 0)
    (s : ∀ i j α k, Z (.strength i j α) k = -Z (.strength j i α) k) :
    wave Z = Z := by
  have e (l k : Field) : byParity Z l k = Z l k := by
    unfold byParity
    split
    · rfl
    · exact (p l k ‹_›).symm
  ext l k
  cases l with
  | bilinear b => exact e _ _
  | strength i j α =>
    simp only [wave,Matrix.of_apply,e]
    rw [s j i α]
    ring

def waves (Z : ℕ → ℕ → Wave) : ℕ → ℕ → Wave := fun m n => wave (Z m n)
def mixtures (μ : ℕ → ℕ → Mixing) : ℕ → ℕ → Mixing := fun m n => orbit (μ m n)

theorem raw (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Wave) (μ : ℕ → ℕ → Mixing) :
    ∃ (X : RawArray p N (waves Z)) (ι : Bare →ₗ[ℂ] X.R), IsBare X (mixtures μ) ι :=
  TargetBareTransport.presentation (fun _ _ => wave_block _) (fun _ _ => wave_swap _)
    fun _ _ => orbit_allowed _

end
end TargetBareClover

#print axioms TargetBareClover.Wave
#print axioms TargetBareClover.byParity
#print axioms TargetBareClover.wave
#print axioms TargetBareClover.wave_block
#print axioms TargetBareClover.wave_swap
#print axioms TargetBareClover.wave_fixed
#print axioms TargetBareClover.waves
#print axioms TargetBareClover.mixtures
#print axioms TargetBareClover.raw
