import Recon.Compose.Points

/-! # `VacuumFixed`: the empty word is invariant under translations -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem vacuumFixed : VacuumFixed Label := by
  intro S G o ax K U a x
  obtain ⟨u, uc, ud, ur, ui⟩ := a.time [] (fun _ => []) positive_nil fun t _ => List.Forall₂.nil
  have o1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- constant on the imaginary axis, so constant in the half plane
  have c : Set.EqOn u (fun _ => K.cls []) {z | 0 < z.im} := by
    refine (ud.analyticOnNhd o1).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp) ?_
    have t : Tendsto (fun s : ℝ => (s * I : ℂ)) (𝓝[≠] 1) (𝓝[≠] I) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => (s * I : ℂ) := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs e
        exact hs (by simpa using congrArg Complex.im e)
    refine t.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with s hs
    exact ui s hs.le
  have time (s : ℝ) : U.trans (s • e0) (K.cls []) = K.cls [] := by
    rw [← ur s]
    have t : Tendsto (fun ε : ℝ => (s + ε * I : ℂ)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.im}] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => (s + ε * I : ℂ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        simpa using this.le
    refine tendsto_nhds_unique ((uc s (by simp)).tendsto.comp t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have : (0 : ℝ) < ε := hε
    exact (c (by simpa using this)).symm
  have e : x = x 0 • e0 + (x - x 0 • e0) := by abel
  rw [e, U.trans_add, a.space _ [] [] (by simp [e0]) positive_nil List.Forall₂.nil, time]

end Recon
