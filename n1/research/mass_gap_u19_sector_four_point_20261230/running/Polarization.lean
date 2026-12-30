import SectorFourth.Word

/-! Recover one entry from four nonnegative quadratic forms. No symmetry of the matrix is used. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
abbrev Six := Fin 6
abbrev Mat := Matrix Six Six ℂ

def phase : Fin 4 → ℂ := ![1,-1,I,-I]

def quad (A : Mat) (p q : Six) (i : Fin 4) : ℂ :=
  A p p + phase i * A p q + conj (phase i) * A q p + A q q

def recover (v : Fin 4 → ℂ) : ℂ :=
  (v 0 - v 1 - I * (v 2 - v 3)) / 4

theorem polarized (A : Mat) (p q : Six) : recover (quad A p q) = A p q := by
  simp [recover,quad,phase]
  have hn := I_sq
  linear_combination (-(A p q - A q p) / 2) * hn

theorem recover_limit {v : ℕ → Fin 4 → ℂ} {a : Fin 4 → ℂ}
    (h : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (a i))) :
    Tendsto (fun n => recover (v n)) atTop (𝓝 (recover a)) :=
  (((h 0).sub (h 1)).sub (((h 2).sub (h 3)).const_mul I)).div_const 4

theorem via_quad {A : ℕ → Mat} {M : Mat}
    (h : ∀ p q i, Tendsto (fun n => quad (A n) p q i) atTop (𝓝 (quad M p q i))) :
    Tendsto A atTop (𝓝 M) := by
  change Tendsto (fun n p q => A n p q) atTop (𝓝 fun p q => M p q)
  refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
  have hr := recover_limit (v := fun n => quad (A n) p q) (a := quad M p q) (h p q)
  simpa only [polarized] using hr

#print axioms SectorRunning.Six
#print axioms SectorRunning.Mat
#print axioms SectorRunning.phase
#print axioms SectorRunning.quad
#print axioms SectorRunning.recover
#print axioms SectorRunning.polarized
#print axioms SectorRunning.recover_limit
#print axioms SectorRunning.via_quad

end SectorRunning
end
