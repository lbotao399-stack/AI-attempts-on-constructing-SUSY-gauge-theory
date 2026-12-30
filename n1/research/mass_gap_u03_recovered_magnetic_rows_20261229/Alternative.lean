import Recovered.Escape

/-! A single separated pair diverges, or all separated pairs converge on this same selection. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)


def admitsBumps (z : SectorLimits F I) (ρ : ℝ) :=
  ∀ (x y : MagCoord) (δ : ℝ), 0 < δ → δ < ρ → δ < 1/2 →
    tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods →
      ¬Tendsto (fun t => (normalizedMass (z.stage t) (cellBump δ x) (cellBump δ y)).re)
        inOrder atTop

def finitePairs (z : SectorLimits F I) : Prop :=
  ∀ (f g : MagCoord → ℝ), Continuous f → Continuous g →
    tsupport f ×ˢ tsupport g ⊆ offPeriods →
      ∃ r : ℝ, Tendsto (fun u => normalizedMass (z.stage u) f g) inOrder (𝓝 (r:ℂ))

theorem finitePairs.admits {ρ : ℝ} (h : finitePairs z₀) : admitsBumps z₀ ρ := by
  intro x y δ _ _ _ e d
  obtain ⟨r,t⟩ := h _ _ (cell_smooth _ _).continuous (cell_smooth _ _).continuous e
  have v := (Complex.continuous_re.tendsto _).comp t
  obtain ⟨_,u,b⟩ := ((v.eventually (gt_mem_nhds (lt_add_one _))).and
    (d.eventually (eventually_ge_atTop (r+1)))).exists
  exact (not_lt_of_ge b) u

theorem ShellSelection.criterion {ρ : ℝ} (e : 0 < ρ) : admitsBumps z₀ ρ ↔ Z.stays := by
  constructor
  · intro h k
    refine lt_of_le_of_ne (Z.good k).2.2 fun j => ?_
    obtain ⟨x,y,δ,u,v,w,d,g⟩ := Z.witness j e
    exact h x y δ u v w d g
  intro a
  have q : finitePairs z₀ := fun _ _ c d b => ⟨_,Z.pair_limit a c d b⟩
  exact q.admits

theorem ShellSelection.equivalent : finitePairs z₀ ↔ Z.stays := by
  exact ⟨fun h => (Z.criterion zero_lt_one).mp h.admits,fun a _ _ c d b =>
    ⟨_,Z.pair_limit a c d b⟩⟩

theorem ShellSelection.exclusive :
    (finitePairs z₀ ∧ Z.stays) ∨
    (¬finitePairs z₀ ∧ ∀ ρ : ℝ, 0 < ρ →
      ∃ (x y : MagCoord) (δ : ℝ), 0 < δ ∧ δ < ρ ∧ δ < 1/2 ∧
        tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods ∧
        Tendsto (fun t => (normalizedMass (z₀.stage t) (cellBump δ x) (cellBump δ y)).re)
          inOrder atTop) := by
  by_cases a : Z.stays
  · exact Or.inl ⟨Z.equivalent.mpr a,a⟩
  refine Or.inr ⟨mt Z.equivalent.mp a,fun _ p => ?_⟩
  unfold ShellSelection.stays at a
  push_neg at a
  obtain ⟨k,b⟩ := a
  exact Z.witness (le_antisymm (Z.good k).2.2 b) p

#print axioms XuGap.MagneticGrid.Recovered.admitsBumps
#print axioms XuGap.MagneticGrid.Recovered.finitePairs
#print axioms XuGap.MagneticGrid.Recovered.finitePairs.admits
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.criterion
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.equivalent
#print axioms XuGap.MagneticGrid.Recovered.ShellSelection.exclusive

end XuGap.MagneticGrid.Recovered
end
