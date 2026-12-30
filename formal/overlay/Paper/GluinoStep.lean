import Paper.GluinoForm

/-! # The gluino form is controlled -/
namespace Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
theorem gluino_controlled {b : ℕ} (hb : 0<b) : ∃ ε c C r : ℝ, 0<ε ∧ 0<c ∧ 0<C ∧ 0<r ∧ r<1 ∧ ∀ (N : ℕ+), b ∣ N.val → ∀ cut : Lattice N,
    Controlled {U : GaugeField N | ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j)-1‖ ≤ ε} (gluinoForm b cut) c C r := by
  obtain ⟨ε,c,ε0,c0,G⟩ := gluino_gap hb
  obtain ⟨C,ρ,C0,ρ0,ρ1,D⟩ := gluino_decay hb
  obtain ⟨C',r,C1,r0,r1,H⟩ := controlled_of_gap (Fin 4 × Fin 3) c0 C0 ρ0 ρ1
  exact ⟨ε,c,C',r,ε0,c0,C1,r0,r1,fun N hN cut => H N _ _ (fun U hU => (G N hN cut U hU).2) (fun U hU => (D N cut).1 U (G N hN cut U hU).1)
    fun U hU V hV p q R h => (D N cut).2 U V (G N hN cut U hU).1 (G N hN cut V hV).1 p q R h⟩
end
end Paper
