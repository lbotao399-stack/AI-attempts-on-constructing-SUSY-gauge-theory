import MinimalCertificate
import Rephasing
import PhaseOffset

/-! All real offsets, with the test inputs needed only at zero.
The chiral sign vector is used solely for the signed index. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side} (m : Matching) (α : Axis → ℝ)

theorem matching_offset (hn : N.val = 20) (u : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) :
    ∃ y, OffsetTest (oriented N m α) y := by
  obtain ⟨_,a,_,sa⟩ := phase_near (α (axesOrder m 0))
  obtain ⟨b,_,sb,_⟩ := phase_near (α (axesOrder m 1))
  obtain ⟨_,c,_,sc⟩ := phase_near (α (axesOrder m 2))
  obtain ⟨d,_,sd,_⟩ := phase_near (α (axesOrder m 3))
  have near (i : Axis) : ‖Complex.exp (-(α (axesOrder m i):ℂ)/20*Complex.I) -
      spinPhases a b c d i‖ ≤ 8/1000 := by
    fin_cases i
    · exact sa
    · exact sb
    · exact sc
    · exact sd
  obtain ⟨y,test⟩ := matching_rephase m hn u s a b c d
  refine ⟨y,shift_scalar_test _ _ y test (oriented_selector N m α).symm ?_⟩
  intro i
  change ‖spinPhases a b c d i • (oriented N m 0).T i - (oriented N m α).T i‖ ≤ _
  rw [norm_sub_rev,oriented_offset m α hn i,← sub_smul,norm_smul,
    CStarRing.norm_of_mem_unitary ((oriented N m 0).shiftU i),mul_one]
  exact near i

theorem all_holonomy (hn : N.val = 20) (e : Order N) (u v : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) (trial : TrialTest (oriented N m 0) v) :
    chargedCount N (pairedLabel m) α = 1 ∧
      kernelDim (magnetic N (pairedLabel m) α) 0 = 2 := by
  obtain ⟨y,t⟩ := matching_offset m α hn u s
  have parity : (chargedCount N (pairedLabel m) 0 : ℤ) % 2 =
      chargedIndex N (pairedLabel m) 0 % 2 :=
    charged_parity _ (magnetic_cap N (pairedLabel m) 0 hn.ge) e
  rw [canonical_one m hn u v s trial] at parity
  apply minimal_from_one_residue _ e hn.ge α 0 ⟨chargedIndex N (pairedLabel m) 0 / 2,
    by omega⟩
  rw [← oriented_charge]
  exact (ker_at_most _ y (oriented_gap m α hn y t)).trans (by decide)

theorem signed_holonomy (hn : N.val = 20) (e : Order N) (u v : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) (trial : TrialTest (oriented N m 0) v)
    (hu : (oriented N m 0).chir *ᵥ u = -u) :
    chargedIndex N (pairedLabel m) α = -1 ∧
    (gamma e (magnetic N (pairedLabel m) α) *
      (1 - dir e (magnetic N (pairedLabel m) α))).trace = -2 := by
  obtain ⟨y,t⟩ := matching_offset m α hn u s
  have neg := (matching_minimal m α hn e u v y s trial hu t).1
  exact ⟨neg,by rw [magnetic_index _ _ hn.ge e,neg]; norm_num⟩

theorem physical_holonomy (hn : N.val = 20) (e : Order N) (u v : LineSite N → ℂ)
    (s : ScalarTest (oriented N m 0) u) (trial : TrialTest (oriented N m 0) v)
    (β : ℝ) (b : Faces N) (z : Signs N) (hz : changeFaces b z = sheets (form (pairedLabel m))) :
    let U := recentered N (pairedLabel m) α z
    0 < gaugeDensity β b U ∧ kernelDim U 0 = 2 ∧ coeffAt e 0 U = 0 ∧ 0 < (coeffAt e 1 U).re := by
  let l := pairedLabel m
  have one : chargedCount N l α = 1 := (all_holonomy m α hn e u v s trial).1
  have even : N.val = 2*10 := hn
  refine ⟨witness_density_pos β _ _ (recentered_witness b l α z hz hn.ge),?_,
    (magnetic_mass_order l α hn.ge 10 even e z).1 0 (by rw [one]; decide),
    (magnetic_coeff_one l α hn.ge 10 even e z).mpr one⟩
  rw [transported_count N l α hn.ge,one,mul_one]

#print axioms matching_offset
#print axioms all_holonomy
#print axioms signed_holonomy
#print axioms physical_holonomy
end Actual1655.EvenFlux
