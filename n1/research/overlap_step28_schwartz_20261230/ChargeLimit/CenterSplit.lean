import ChargeLimit.CenterReading

/-! Integrate a supported polynomial identity without assuming
bounded scores. Check both terms before splitting the signed integral. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Contact (weighted)
open LatticeWard (Readable)

variable {A B E : Mark N}

def Valid (β : ℝ) (c : SU2 → ℝ) (Y : Mark N) :=
  Readable β c (fun U => undo N (Y U))

lemma weighted_congr (h : ∀ U, wilsonWeight β c U ≠ 0 → A U = B U) :
    weighted β c A = weighted β c B := by
  funext U
  by_cases h' : wilsonWeight β c U = 0
  · simp [weighted,h']
  rw [weighted,weighted,h U h']

lemma admitted_valid (β : ℝ) (hc : IsCutoff c) (h : Admitted E) : Valid β c E := by
  obtain ⟨Y,hy,he⟩ := h.map (undo N)
  have l : weighted β c Y = weighted β c (fun U => undo N (E U)) :=
    weighted_congr fun U hu => he U ((wilsonFamily N β hc).regular U hu)
  unfold Valid Readable
  rw [← l]
  exact LatticeWard.readable β hc hy

theorem split (h : ∀ U, wilsonWeight β c U ≠ 0 → convertRaw N (A U) = B U + E U)
    (ha : Readable β c A) (he : Valid β c E) :
    Valid β c B ∧ read β c B = expectation β c A - read β c E := by
  have h' : weighted β c (fun U => undo N (B U)) =
      weighted β c (fun U => A U - undo N (E U)) := by
    apply weighted_congr
    intro U hu
    apply eq_sub_iff_add_eq.mpr
    rw [← map_add,← h U hu,inverse]
  constructor
  · unfold Valid Readable
    rw [h']
    exact ha.sub he
  rw [read,read,← LatticeWard.expect_sub ha he,LatticeWard.expect,LatticeWard.expect,h']

theorem deletion (hc : IsCutoff c)
    (h : ∀ U, wilsonWeight β c U ≠ 0 → convertRaw N (A U) = B U + E U)
    (ha : Readable β c A) (hz : expectation β c A = 0) (he : Admitted E) :
    Valid β c B ∧ Valid β c E ∧ read β c B = -read β c E := by
  have k := admitted_valid β hc he
  obtain ⟨p,q⟩ := split h ha k
  rw [hz,zero_sub] at q
  exact ⟨p,k,q⟩

end ChargeLimit.Center
