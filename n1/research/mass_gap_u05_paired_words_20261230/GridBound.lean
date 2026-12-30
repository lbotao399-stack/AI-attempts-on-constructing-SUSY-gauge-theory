import PairedWords.ChangeLimit
import PairedWords.Reflection

/-! The paired plane supplies both estimates for shifted words, even before the subtraction is made translation invariant. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {z : ScalarMap} {L : Mark → ℂ}

structure OnGrid (D : Notes tr) (i : ℕ) (μ : Fin 4) : Prop where
  bounds : ∀ δ : ℝ, 0 < δ → FixedPairs D i μ δ
  forms : ∀ δ : ℝ, 0 < δ → FixedForms D i μ δ

theorem AtPeriod.on_grid (c : AtPeriod D i μ) : OnGrid D i μ := by
  refine ⟨c.pair_bound,?_⟩
  intro δ hd k W hw a η he
  have hn := price_nonneg a
  have hp : 0 < price a + 1 := by positivity
  filter_upwards [(c δ hd k W hw).close (div_pos he hp)] with N hN
  obtain ⟨P,hP,hM⟩ := hN
  obtain ⟨t,ht,ht'⟩ := near_gram a hM hP
  refine ⟨t,ht,ht'.trans ?_⟩
  rw [mul_div_assoc',div_le_iff₀ hp,mul_comm η]
  exact mul_le_mul_of_nonneg_right (by linarith) he.le

theorem OnGrid.adjust (g : OnGrid D i μ) (h : ∀ δ : ℝ, 0 < δ → Compatible D i μ δ z) :
    OnGrid (resetScalar D z) i μ :=
  ⟨fun δ hd => (h δ hd).pairs (g.bounds δ hd) (g.forms δ hd),
    fun δ hd => (h δ hd).forms (g.bounds δ hd) (g.forms δ hd)⟩

theorem OnGrid.exact (g : OnGrid D i μ) : OnGrid (exactNotes D) i μ :=
  g.adjust (fun _ _ => exact_compatible)

#print axioms PairedWords.OnGrid
#print axioms PairedWords.AtPeriod.on_grid
#print axioms PairedWords.OnGrid.adjust
#print axioms PairedWords.OnGrid.exact

end PairedWords
end
