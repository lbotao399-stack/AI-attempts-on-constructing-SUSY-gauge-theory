import CutJet

/-! Strict massless positivity at the exceptional labels and the complete even sector. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {N : Side}

theorem cut_open (β : ℝ) (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      0 < gaugeDensity β (sheets (form l)) (curve N l t) ∧
      (∃ i, corrected (sheets (form l)) (curve N l t) 0 i (axisB l) ≠ 1) ∧
      kernelDim (curve N l t) 0 = 0 := by
  obtain ⟨sz,ha,hb,hab,_⟩ := cut_spec l exc
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (blockL l).card by omega)
  have hc : Tendsto (curve N l) (𝓝[≠] (0:ℝ)) (𝓝 (curve N l 0)) :=
    (cutPath_cont N _ _ _ _).continuousWithinAt
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| < Real.pi :=
    (show Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 |(0:ℝ)|) from
      continuous_abs.continuousWithinAt).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  rw [cut_table N l exc]
  have pos : 0 < gaugeDensity β (faces (sideR l) (sideL l)) (curve N l 0) := by
    rw [curve,cutPath_zero]
    exact links_positive β N _ _
  have p := shifted_near β _ (faces_sym _ _ _) _ _ pos (cut_regularized N l exc).2.1
  filter_upwards [hc.eventually p,ht,self_mem_nhdsWithin,cut_det_near N l hn exc,
    (cutPath_positive β N (sideR l) (sideL l) (axisA l) (axisB l)).filter_mono
      nhdsWithin_le_nhds] with t ht' hlt hne hd hpos
  refine ⟨hpos,⟨i,?_⟩,small_injective _ _ ht'.2 hd⟩
  exact cutPath_nonflat N hn _ _ _ _ i hab (ne_of_mem_of_not_mem hi ha)
    (ne_of_mem_of_not_mem hi hb) (decide_eq_true hi) t hne hlt

theorem cut_witnesses (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (hn : 2 ≤ N.val) (exc : exceptional l = true) :
    ∃ z, changeFaces b z = sheets (form l) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ),
        0 < gaugeDensity β b (flipLinks (curve N l t) z) ∧
        flipLinks (curve N l t) z ∈ tsupport (gaugeDensity β b) ∧
        (∃ i, corrected b (flipLinks (curve N l t) z) 0 i (axisB l) ≠ 1) ∧
        kernelDim (flipLinks (curve N l t) z) 0 = 0 := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  refine ⟨z,hz,?_⟩
  have back : b = changeFaces (sheets (form l)) z := by rw [← hz,change_twice]
  rw [back]
  filter_upwards [cut_open β N l hn exc] with t ht
  obtain ⟨hp,⟨i,hi⟩,hk⟩ := ht
  have hs : curve N l t ∈ tsupport (gaugeDensity β (sheets (form l))) :=
    subset_closure (Function.mem_support.mpr hp.ne')
  refine ⟨by rw [change_density]; exact hp, (change_support _ _ _ _).mpr hs,
    ⟨i,by rw [change_corrected]; exact hi⟩,?_⟩
  rw [change_kernel _ (support_cap β _ (sheet_label N l).1 _ hs) z,hk]

theorem cut_massless (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (exc : exceptional l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    (partition β b e 0).im = 0 ∧ 0 < (partition β b e 0).re := by
  have hn : 2 ≤ N.val := by
    have q : 0 < N.val := N.property
    rw [even] at q ⊢
    omega
  constructor
  · rw [← partition_eval β _ h.1 n even,← Polynomial.coeff_zero_eq_eval_zero]
    exact (partition_coeff_nonnegative β _ h.1 n even e 0).1
  exact cut_positive_of_limit β b l h exc n even e (cut_jet N l hn exc)

theorem zero_sheets (N : Side) :
    sheets (form (false,false,false,false,false,false)) = untwisted N := by
  funext x i j
  fin_cases i <;> fin_cases j <;> simp [sheets,form,untwisted]

theorem even_massless (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (ev : fluxParity l = false) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    (partition β b e 0).im = 0 ∧ 0 < (partition β b e 0).re := by
  by_cases cutl : cut l = true
  · by_cases z : l = (false,false,false,false,false,false)
    · obtain ⟨s,hs⟩ := to_sheet b l h
      rw [← change_partition β b h.1 n even e s,hs,z,zero_sheets]
      exact untwisted_massless β n even e
    exact cut_massless β b l h (by simp [exceptional,ev,cutl,z]) n even e
  exact regular_massless β b l h (by simp [regular,ev,cutl]) n even e

theorem even_nonnegative_mass (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (ev : fluxParity l = false) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (m : ℝ) (hm : 0 ≤ m) :
    (partition β b e m).im = 0 ∧ 0 < (partition β b e m).re := by
  rcases hm.eq_or_lt with rfl|p
  · rw [Complex.ofReal_zero]
    exact even_massless β b l h ev n even e
  exact positive_mass β b l h ev n even e m p

#print axioms cut_open
#print axioms cut_witnesses
#print axioms cut_massless
#print axioms zero_sheets
#print axioms even_massless
#print axioms even_nonnegative_mass
end Actual1655.EvenFlux
