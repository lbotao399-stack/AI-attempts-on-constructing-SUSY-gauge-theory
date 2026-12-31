import PairedWords.LevelData

/-! Collapse the local history estimates with the common coupling feedback bound, keeping t fixed throughout. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
variable {M ε : ℝ} {t N : ℕ} {u : ℕ → ℕ → ℝ}
open XuGap.ActualFiniteSU2OverlapU01
variable {Ω : Type}
variable [MeasurableSpace Ω] {ν : Measure Ω}
variable [∀ s, CompleteSpace (E s)] {I : Type} {A B : Matrix I I ℂ}

theorem LevelData.recorded (g : LevelData A B u t N M Ω E)
    (h : Feedback u) (ht : t ≤ N) (hM : 1 ≤ M) :
    Recorded A B (M^2) (allowance t N) := by
  have hm : M ≤ M^2 := by nlinarith
  have he : 0 ≤ allowance t N := by unfold allowance; positivity
  have hx := g.path.compare g.β g.γ g.p g.q h ht g.pos g.total g.links
  refine ⟨Ω,E t,inferInstance,inferInstance,inferInstance,⟨{
    ν := g.ν
    p := g.path.law g.β t
    q := g.path.law g.γ t
    shared := hx.weaken (mul_le_mul_of_nonneg_right hm he)
    F := g.F
    G := g.G
    leftKet := g.mf
    rightKet := g.mg
    kets := ?_
    L := fun x y w => atRetained (g.T w) (g.V w) (g.insertion x y w)
    R := fun x y w => atRetained (g.S w) (g.V w) (g.insertion x y w)
    leftRow := fun x y => row_measurable g.mt (g.mi x y) g.mv
    rightRow := fun x y => row_measurable g.ms (g.mi x y) g.mv
    rows := ?_
    original := g.original
    paired := g.paired }⟩⟩
  · filter_upwards [g.gas] with w hw
    exact (hw.estimate (h.1 _ _)).weaken hm
      (mul_le_mul hm (h.rate t N ht) (h.1 _ _) (sq_nonneg _))
  · intro x y
    filter_upwards [g.columns,g.marked x y,g.bra] with w hw hb hv
    exact step_rows h ht g.pos g.total hw hv hb hM

#print axioms PairedWords.LevelData.recorded

end PairedWords
end
