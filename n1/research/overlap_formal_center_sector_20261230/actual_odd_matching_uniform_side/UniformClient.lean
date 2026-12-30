import UniformOffset
import PlaneAssembly

/-! At fixed side use the full signed AP Cartan shifts. The trial and
hyperplane can share one spinor, a scalar ground state with spin (--). -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem scale_at_most (t : ℝ) (ht : 0 < t) (W : WilsonFrame I) (u : I → ℂ)
    (gap : ∀ w, star u ⬝ᵥ w = 0 →
      t * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w) :
    Module.finrank ℂ W.overlap.mulVecLin.ker ≤ 1 := by
  by_cases h : W.overlap.det = 0
  · obtain ⟨x,nx,dx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have sx (w : I → ℂ) (hw : W.overlap *ᵥ w = 0) :
        ovEnergy W *ᵥ w = ((0:ℝ):ℂ) • w := by
      rw [ovEnergy,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero,Complex.ofReal_zero,zero_smul]
    refine finrank_le_one_iff.mpr ⟨⟨x,dx⟩,?_⟩
    intro w
    obtain ⟨c,hc⟩ := low_mode_line (ovEnergy W) u t 0 gap ht
      x nx (sx x dx) w.val (sx _ w.property)
    exact ⟨c,Subtype.ext hc⟩
  exact rank_one_test W.overlap 0 0 (by simpa using h)


variable {N : Side} (m : Matching) (α : Axis → ℝ)

theorem at_zero (hn : 20 ≤ N.val) (μ : ℝ) (v : LineSite N → ℂ)
    (s : ScaleTest (fluxAngle N) (oriented N m 0) v)
    (seed : PlaneVector (oriented N m 0) (fluxAngle N) μ v) :
    chargedCount N (pairedLabel m) 0 = 1 := by
  have p := angle_pos N
  have q := angle_small hn
  have safe := safe_at m 0 hn
  rw [← oriented_charge]
  exact gw_one _ safe (fluxAngle N/128) (by linarith) (by linarith) v v
    (pass_scale _ p q _ safe _ _ (matching_trial m hn μ v seed))
    (gap_scale _ p q _ safe (matching_square m 0 hn) v (weaken_scale p s))

theorem sign_at_zero (hn : 20 ≤ N.val) (e : Order N) (μ : ℝ) (v : LineSite N → ℂ)
    (s : ScaleTest (fluxAngle N) (oriented N m 0) v)
    (seed : PlaneVector (oriented N m 0) (fluxAngle N) μ v)
    (hu : (oriented N m 0).chir *ᵥ v = -v) :
    chargedIndex N (pairedLabel m) 0 = -1 := by
  have p := angle_pos N
  have count := at_zero m hn μ v s seed
  have gap := gap_scale _ p (angle_small hn) _ (safe_at m 0 hn)
    (matching_square m 0 hn) v (weaken_scale p s)
  have plus : lineChiralDim (N:=N) (angle (pairedLabel m) 0) (0,0) 1 = 0 := by
    apply gap_no_plus (firstLine N (pairedLabel m) 0) (fluxAngle N/128) (by linarith) v hu
    intro w hw
    have g := gap w hw
    rw [ovEnergy,oriented,perm_overlap] at g
    exact g
  rw [chargedCount,charged_split _ (magnetic_cap N _ 0 hn) e,plus,zero_add] at count
  rw [chargedIndex,lineIndex,plus,count]
  norm_num

theorem uniform_count (hn : 20 ≤ N.val) (e : Order N) (μ : ℝ) (v : LineSite N → ℂ)
    (s : ScaleTest (fluxAngle N) (oriented N m 0) v)
    (seed : PlaneVector (oriented N m 0) (fluxAngle N) μ v) :
    chargedCount N (pairedLabel m) α = 1 ∧
      kernelDim (magnetic N (pairedLabel m) α) 0 = 2 := by
  obtain ⟨u,h⟩ := scale_offset m α hn v s
  have parity : (chargedCount N (pairedLabel m) 0 : ℤ) % 2 =
      chargedIndex N (pairedLabel m) 0 % 2 :=
    charged_parity _ (magnetic_cap N (pairedLabel m) 0 hn) e
  rw [at_zero m hn μ v s seed] at parity
  apply minimal_from_one_residue _ e hn α 0 ⟨chargedIndex N (pairedLabel m) 0 / 2,by omega⟩
  rw [← oriented_charge]
  have p := angle_pos N
  have gap := gap_scale _ p (angle_small hn) _ (safe_at m α hn)
    (matching_square m α hn) u h
  exact (scale_at_most (fluxAngle N/128) (by linarith) _ u gap).trans (by decide)

theorem uniform_sign (hn : 20 ≤ N.val) (e : Order N) (μ : ℝ) (v : LineSite N → ℂ)
    (s : ScaleTest (fluxAngle N) (oriented N m 0) v)
    (seed : PlaneVector (oriented N m 0) (fluxAngle N) μ v)
    (hu : (oriented N m 0).chir *ᵥ v = -v) :
    chargedIndex N (pairedLabel m) α = -1 ∧
    (gamma e (magnetic N (pairedLabel m) α) *
      (1 - dir e (magnetic N (pairedLabel m) α))).trace = -2 := by
  have neg := (charged_holonomy _ e hn α 0).trans (sign_at_zero m hn e μ v s seed hu)
  exact ⟨neg,by rw [magnetic_index _ _ hn e,neg]; norm_num⟩

theorem uniform_vacuum (β : ℝ) (b : Faces N) (m : Matching) (h : Labelled b (pairedLabel m))
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N) (μ : ℝ) (v : LineSite N → ℂ)
    (s : ScaleTest (fluxAngle N) (oriented N m 0) v)
    (seed : PlaneVector (oriented N m 0) (fluxAngle N) μ v) (α : Axis → ℝ) :
    (∃ z, changeFaces b z = sheets (form (pairedLabel m)) ∧
      0 < gaugeDensity β b (recentered N (pairedLabel m) α z) ∧
      kernelDim (recentered N (pairedLabel m) α z) 0 = 2 ∧
      coeffAt e 0 (recentered N (pairedLabel m) α z) = 0 ∧
      0 < (coeffAt e 1 (recentered N (pairedLabel m) α z)).re) ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧
    0 < ((partitionPoly β b e).coeff 1).re ∧
    (partition β b e 0 = 0 ↔ ∀ U ∈ tsupport (gaugeDensity β b), 2 ≤ kernelDim U 0) := by
  let l := pairedLabel m
  have one : chargedCount N l α = 1 := (uniform_count m α hn e μ v s seed).1
  obtain ⟨z,hz⟩ := to_sheet b l h
  have two : kernelDim (recentered N l α z) 0 = 2 := by
    rw [transported_count N l α hn,one,mul_one]
  refine ⟨⟨z,hz,witness_density_pos β _ _ (recentered_witness b l α z hz hn),two,
    (magnetic_mass_order l α hn n even e z).1 0 (by rw [one]; decide),
    (magnetic_coeff_one l α hn n even e z).mpr one⟩,
    (partition_coeff_nonnegative β b h.1 n even e 1).1,?_,
    constant_zero_iff_floor β b h.1 n even e⟩
  exact (linear_iff_two β b h.1 n even e).mpr
    ⟨_,(recentered_support β b l z hz α).mpr (magnetic_supported β N l α hn),two⟩

#print axioms scale_at_most
#print axioms at_zero
#print axioms sign_at_zero
#print axioms uniform_count
#print axioms uniform_sign
#print axioms uniform_vacuum
end Actual1655.EvenFlux
