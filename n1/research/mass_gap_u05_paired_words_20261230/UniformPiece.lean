import PairedWords.SingleBound
import PairedWords.Inward
import PairedWords.MoveOrdered

/-! The Baire estimate controls every translation in one cell with the selected directions. The mean is exactly invariant. -/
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
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction}

theorem OnGrid.uniform_piece (g : OnGrid D i μ) (hz : ScalarRegular D i V)
    (hv : V ∈ D.G) (hd : 0 < δ) (hr : 0 < R)
    (hf : tsupport f ⊆ band tr i μ δ ∩ room tr i μ R s) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ v : E4, inward s R v →
      ‖deviation D i N μ V (shiftT v f)‖ ≤ C := by
  have hst := strict_mark.mpr ⟨hv,hf.trans Set.inter_subset_left⟩
  have hc : HasCompactSupport f := compact_support hst.2.1 (List.mem_singleton_self _)
  obtain ⟨p,B,hp,h⟩ := g.band_control hz hv (lt_min hd hr)
  obtain ⟨C,hC⟩ := (compact_cube (R := R)).bddAbove_image
    (hp.comp (shift_cont hc)).continuousOn
  refine ⟨|B| * C,?_⟩
  filter_upwards [h] with N hN v h₁
  refine (hN _ (step_inside hf h₁)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_abs_self B) (apply_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left (hC ⟨v,h₁.cube,rfl⟩) (abs_nonneg _))

theorem in_shifted_box {N : ℕ} (hd : 0 < δ) (hN : ‖delta tr μ N‖ ≤ δ / 4)
    (hf : tsupport f ⊆ band tr i μ δ) :
    InBox tr i (shiftT (delta tr μ N) f) := by
  have h := (strict_mark (A := Set.univ) (V := (0 : Label))).mpr ⟨Set.mem_univ _,hf⟩
  have near : NearList δ [((0 : Label),f)] [((0 : Label),shiftT (delta tr μ N) f)] :=
    .cons ⟨rfl,move_mem hN f⟩ .nil
  exact inBox_of_inside (half_pos hd) (near_inside near h.2.1) (List.mem_singleton_self _)

#print axioms PairedWords.OnGrid.uniform_piece
#print axioms PairedWords.in_shifted_box

end PairedWords
end
