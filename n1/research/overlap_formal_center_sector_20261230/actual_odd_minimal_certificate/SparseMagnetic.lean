import MatchingLines
import GapSign
import ShiftGap
import PlaneWeyl

/-! No Wilson gap, polar sign estimate, spectral index, determinant,
inverse or numerical near-zero vector of D is an input here. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem ker_at_most (W : WilsonFrame I) (u : I → ℂ)
    (gap : ∀ w, star u ⬝ᵥ w = 0 →
      (1/20000:ℝ) * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w) :
    Module.finrank ℂ W.overlap.mulVecLin.ker ≤ 1 := by
  by_cases h : W.overlap.det = 0
  · obtain ⟨x,nx,dx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have sx (w : I → ℂ) (hw : W.overlap *ᵥ w = 0) :
        ovEnergy W *ᵥ w = ((0:ℝ):ℂ) • w := by
      rw [ovEnergy,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero,Complex.ofReal_zero,zero_smul]
    refine finrank_le_one_iff.mpr ⟨⟨x,dx⟩,?_⟩
    intro w
    obtain ⟨c,hc⟩ := low_mode_line (ovEnergy W) u (1/20000) 0 gap (by norm_num)
      x nx (sx x dx) w.val (sx _ w.property)
    exact ⟨c,Subtype.ext hc⟩
  exact rank_one_test W.overlap 0 0 (by simpa using h)

def OffsetTest (W : WilsonFrame I) (u : I → ℂ) : Prop :=
  ∀ w, star u ⬝ᵥ w = 0 →
    (1284/100000:ℝ) * (star w ⬝ᵥ w).re ≤ tested (scalarLap W) w ∧
    (2634/100000:ℝ) * (star w ⬝ᵥ w).re - (135/10000:ℝ) * tested (spinSelector W) w ≤
      tested (scalarLap W) w

variable {N : Side} (m : Matching) (α : Axis → ℝ)

theorem oriented_energy (hn : N.val = 20) :
    let W := oriented N m α
    (967/1000:ℝ) • (1:Op (LineSite N)) + (15/1000:ℝ) • bothPlanes W ≤ W.H * W.H := by
  obtain ⟨_,a,b,c,d,e,f⟩ := paired_table m
  exact pair_lower _ (plane_correction _ 0 1 (by decide) (oriented_pair m α hn 0 1 a))
    (plane_correction _ 2 3 (by decide) (oriented_pair m α hn 2 3 b))
    (oriented_cross m α N 0 2 c) (oriented_cross m α N 0 3 d)
    (oriented_cross m α N 1 2 e) (oriented_cross m α N 1 3 f)

theorem oriented_gap (hn : N.val = 20) (u : LineSite N → ℂ)
    (s : OffsetTest (oriented N m α) u) (w : LineSite N → ℂ) (hw : star u ⬝ᵥ w = 0) :
    1/20000 * (star w ⬝ᵥ w).re ≤ tested (ovEnergy (oriented N m α)) w := by
  let W := oriented N m α
  have b := tested_mono (weighted_lower W (oriented_safe m α hn) _ _
    (both_range W).1 (both_range W).2 (oriented_energy m α hn)
    (both_spin W) (spinSelector_chir W)) w
  simp only [tested_sub,tested_add,tested_smul,tested_one] at b
  obtain ⟨first,second⟩ := s w hw
  unfold W at b
  linarith [tested_nonneg w]

theorem canonical_one (hn : N.val = 20) (u v : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) (trial : TrialTest (oriented N m 0) v) :
    chargedCount N (pairedLabel m) 0 = 1 := by
  rw [← oriented_charge]
  exact sharp_one _ (oriented_safe m 0 hn) _ (both_range _).1 (both_range _).2
    (oriented_energy m 0 hn) (both_spin _) _ _ s trial

theorem canonical_index (hn : N.val = 20) (e : Order N) (u v : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) (trial : TrialTest (oriented N m 0) v)
    (hu : (oriented N m 0).chir *ᵥ u = -u) :
    chargedIndex N (pairedLabel m) 0 = -1 := by
  apply negative_charged_index _ _ hn.ge e u (canonical_one m hn u v s trial) hu
  intro w hw
  have gap := scalar_pass _ (oriented_safe m 0 hn) _ (both_range _).1 (both_range _).2
    (oriented_energy m 0 hn) (both_spin _) u s w hw
  rw [ovEnergy,oriented,perm_overlap] at gap
  unfold ovEnergy
  linarith [tested_nonneg w]

theorem matching_minimal (hn : N.val = 20) (e : Order N)
    (u v y : LineSite N → ℂ) (s : ScalarTest (oriented N m 0) u)
    (trial : TrialTest (oriented N m 0) v) (hu : (oriented N m 0).chir *ᵥ u = -u)
    (offset : OffsetTest (oriented N m α) y) :
    chargedIndex N (pairedLabel m) α = -1 ∧ chargedCount N (pairedLabel m) α = 1 ∧
      kernelDim (magnetic N (pairedLabel m) α) 0 = 2 := by
  have neg := canonical_index m hn e u v s trial hu
  refine ⟨(charged_holonomy _ e hn.ge α 0).trans neg,?_⟩
  apply minimal_from_one_residue _ e hn.ge α 0 ⟨-1,by rw [neg]; norm_num⟩
  rw [← oriented_charge]
  exact (ker_at_most _ y (oriented_gap m α hn y offset)).trans (by decide)

#print axioms ker_at_most
#print axioms oriented_energy
#print axioms oriented_gap
#print axioms canonical_one
#print axioms canonical_index
#print axioms matching_minimal
end Actual1655.EvenFlux
