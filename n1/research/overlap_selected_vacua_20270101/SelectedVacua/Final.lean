import SelectedVacua.Range

/-! The gap implication enters here. Preserve the same renormalization, continuum family, selection and measured square. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open VacuumShare PressureRatio LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} {zero : Bool}
  {S : Disk fam} {Q : ℕ → ℝ → Prop}
variable {tr : Trajectory} {R : Renormalization tr} {v : Vacua} {ξ : ℂ}

theorem Constructed.good (h : Constructed R v ξ) :
    ∀ᵐ a ∂v.μ, Good (v.T a) ∧ MeasuredSquare (v.T a) ξ :=
  h.2.2.mono fun a t =>
    ⟨⟨LatticeGap.SYM.wightman t.1,t.2.1,t.1.a_pos,{t.1 with},gapOfTheory (v.T a) t.1⟩,t.2.2⟩

theorem OnAxes.massless (h : OnAxes (massless tr)) : LatticeGap.FinalMassless := by
  obtain ⟨p,c,hp,hc,r,w,b,u⟩ := h
  exact ⟨_,r,w,fun _ _ => rfl,u.1,u.good.mono fun _ z => z.1⟩

theorem Covered.massless (h : Covered S l K C₁ Q true) : LatticeGap.FinalMassless := by
  obtain ⟨_,_,_,a⟩ := h.exists_coupling
  exact a.axes.massless

theorem Covered.final (h : Covered S l K C₁ Q zero) : LatticeGap.Final :=
  final_of_existence h.existence

end SelectedVacua

#print axioms SelectedVacua.Constructed.good
#print axioms SelectedVacua.OnAxes.massless
#print axioms SelectedVacua.Covered.massless
#print axioms SelectedVacua.Covered.final
