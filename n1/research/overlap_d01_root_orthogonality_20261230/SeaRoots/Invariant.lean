import SeaRoots.Cycle

/-! A joint rotation compares signed entries on the same histories. No modulus or Cauchy bound enters this identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


include hs in
theorem compare {f w v u : Family s} (g : Frames s.reference.geometry.n)
    (hf : ∀ X, f (gauge g X) = pull g (v X))
    (hw : ∀ X, w (gauge g X) = pull g (u X)) : mixed s f w = mixed s v u := by
  unfold mixed links
  rw [← gauge_integral g (weight s f w)]
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with X
  unfold weight
  rw [invariant_sea,hf,hw]
  by_cases h : sea s X = 0
  · simp [h]
  rw [← turn_center g (sea_active s hs h),pair_turn]

theorem rotate_three {D : Type*} (F : Fin 3 → D) (h : ∀ i, F i = F (i+1))
    (a : Fin 3) : F a = F 0 := by
  have h₀ : F 0 = F 1 := h 0
  have h₁ : F 1 = F 2 := h 1
  fin_cases a
  · rfl
  · exact h₀.symm
  · exact (h₀.trans h₁).symm

variable {ι κ : Type*}

include hs in
theorem same_color (x : Site s.reference.geometry.n) (a : Fin 3)
    (I : Finset ι) (J : Finset κ) (z : ι → ℂ) (b : κ → ℂ)
    (p : ι → Route x) (q : κ → Route x) :
    mixed s (packet (x,a) I z p) (packet (x,a) J b q) =
      mixed s (packet (x,0) I z p) (packet (x,0) J b q) := by
  apply rotate_three (fun j => mixed s (packet (x,j) I z p) (packet (x,j) J b q))
  exact fun j => compare hs (cycleSites _) (cycle_packet x j I z p) (cycle_packet x j J b q)

#print axioms XuGap.SeaRoots.compare
#print axioms XuGap.SeaRoots.rotate_three
#print axioms XuGap.SeaRoots.same_color

end XuGap.SeaRoots
