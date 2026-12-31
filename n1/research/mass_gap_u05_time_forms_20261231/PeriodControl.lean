import TimeForms.OpenSupports

/-! Apply the witness Baire estimate before fixing a period. The seminorm and price may depend on that period. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

-- The scaling step follows PairedWords.Fixed.fixed_control with the outer filter retained.
theorem period_control {D : Fin k → Submodule ℂ Test} {L : ℕ → ℕ → Forms k} (hD : ∀ j, IsClosed (D j : Set Test))
    (hc : ∀ i N, Continuous (L i N))
    (hb : ∀ f, (∀ j, f j ∈ D j) → ∀ᶠ i in atTop, ∃ C : ℝ, ∀ᶠ N in atTop, ‖L i N f‖ ≤ C) :
    ∀ᶠ i in atTop, CommonControl D (L i) := by
  letI : (uniformity Test).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI : CompleteSpace Test := XuGap.NativeSchwartz.test_complete E4
  have b := LatticeDag.ChargeWitness.baire D hD L hc hb
  filter_upwards [b] with i e
  obtain ⟨U,hU,M,hM⟩ := e
  obtain ⟨s,δ,hδ,hs⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).mp hU
  refine ⟨_,(δ⁻¹)^k * M,sup_read s,?_⟩
  filter_upwards [hM] with N hN f hf
  refine LatticeDag.ChargeWitness.scale D (L i N) _ hδ ?_ f hf
  intro g hg
  exact hN g (fun j => ⟨(hg j).1,hs (by rw [Seminorm.mem_ball,sub_zero]; exact (hg j).2)⟩)

#print axioms TimeForms.period_control

end TimeForms
end
