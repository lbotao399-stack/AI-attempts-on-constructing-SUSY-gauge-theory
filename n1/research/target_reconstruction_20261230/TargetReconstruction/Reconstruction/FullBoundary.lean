import TargetReconstruction.Reconstruction.Nodes
import Recon.Proof.TubeFunction
import LatticeGap.Checks.Tube

/-! # Boundary values for all Schwartz functions (node `FullBoundary`)

The function in the tube is `w (R z)` with a distribution `w` and kernels `R z` that do not depend on the theory. Its integral against a test
function is a chain of fields and damping operators, and compact support is not needed for the limit. -/

noncomputable section
open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors LatticeDag.FieldNodes
namespace Recon

/-- One family of test functions `R z` gives a function in the tube for each theory, with boundary values for all test functions, also without
compact support. -/
theorem exists_kernels (k : ℕ) : ∃ R : (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ), ContinuousOn R (tube k) ∧
    ∀ (T : Theory) (_ : Core T) (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H), IsSmearing T V Φ →
      DifferentiableOn ℂ (fun z => ⟪(T.Ω : T.H), Φ (R z)⟫_ℂ) (tube k) ∧
      ∀ h : Fin k → Test, (∀ ε > 0, Integrable fun x : Fin k → E4 => ⟪(T.Ω : T.H), Φ (R (bd x ε))⟫_ℂ * ∏ j, h j (x j)) ∧
        Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, ⟪(T.Ω : T.H), Φ (R (bd x ε))⟫_ℂ * ∏ j, h j (x j)) (𝓝[>] 0)
          (𝓝 ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (V j) (h j)).prod T.Ω : T.H)⟫_ℂ) := by
  rcases k with _ | n
  · have v : (volume : Measure (Fin 0 → E4)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac _
    obtain ⟨P, hP⟩ := productFunction 0 Fin.elim0
    refine ⟨fun _ => P, continuousOn_const, fun T hT V Φ hΦ => ?_⟩
    have e : ⟪(T.Ω : T.H), Φ P⟫_ℂ = 1 := by
      rw [hΦ Fin.elim0 P hP]; simp [hT.vacuum_norm, inner_self_eq_norm_sq_to_K]
    simp only [e]
    refine ⟨differentiableOn_const _, fun h => ⟨fun ε _ => ?_, ?_⟩⟩
    · rw [v]; simp
    · simp [v, hT.vacuum_norm, inner_self_eq_norm_sq_to_K]
  obtain ⟨β, β1, κ, hκ, ρ, ρ1, hR⟩ := kernels_of_nodes (expFamily_of expFactor) cutoff coneDecay transform attach
  obtain ⟨R, cR, dR, bR⟩ := hR n
  refine ⟨R, cR, fun T hT V Φ hΦ => ?_⟩
  let w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ (T.Ω : T.H)).comp Φ
  have hw (P) : w P = ⟪(T.Ω : T.H), Φ P⟫_ℂ := rfl
  simp only [← hw]
  refine ⟨dR w, fun h => ?_⟩
  obtain ⟨P, hPx⟩ := productFunction (n + 1) h
  have a (ε : ℝ) (ε0 : 0 < ε) (x : Fin (n + 1) → E4) : w (R (bd x ε)) * ∏ j, h j (x j) = w (P x • tr x (R (bd 0 ε))) := by
    rw [boundary_shift bR ε0 x, hw, commonShift T hT V Φ hΦ, ← hw, hPx, mul_comm, map_smul, smul_eq_mul]
  refine ⟨fun ε ε0 => ?_, ?_⟩
  · simp only [a ε ε0]
    obtain ⟨c, i⟩ := shiftFamily (n + 1) P (R (bd 0 ε))
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin (n + 1) → E4) ℂ) ((normSeminorm ℂ ℂ).comp w.toLinearMap)
      (continuous_norm.comp w.continuous)
    refine Integrable.mono' (g := fun x => (C : ℝ) * ∑ q ∈ s, SchwartzMap.seminorm ℂ q.1 q.2 (P x • tr x (R (bd 0 ε))))
      ((integrable_finsetSum _ fun q _ => i q.1 q.2).const_mul _)
      (w.continuous.comp (P.continuous.smul c)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    refine (hC _).trans ?_
    change (C : ℝ) * s.sup (schwartzSeminormFamily ℂ (Fin (n + 1) → E4) ℂ) _ ≤ _
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun q _ => apply_nonneg _ _) fun q hq => ?_
    exact Finset.single_le_sum (f := fun q : ℕ × ℕ => SchwartzMap.seminorm ℂ q.1 q.2 (P x • tr x (R (bd 0 ε))))
      (fun q _ => apply_nonneg _ _) hq
  · have key (ε : ℝ) (ε0 : 0 < ε) : ∫ x : Fin (n + 1) → E4, w (R (bd x ε)) * ∏ j, h j (x j) =
        ⟪(T.Ω : T.H), (chain T n V h fun _ => κ ε : T.H)⟫_ℂ := by
      simp only [a ε ε0, map_smul, smul_eq_mul]
      rw [exchange_of familyIntegral shiftFamily (n + 1) w P (R (bd 0 ε)),
        ← insertion_of productFunction attach shiftFamily T hT n V h (fun _ => κ ε) ρ ρ1]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      have e := hΦ (fun j => SchwartzMap.compSubConstCLM ℂ (a j) (h j)) (tr a P) fun x => by
        simp only [SchwartzMap.compSubConstCLM_apply, hPx, Pi.sub_apply]
      have b := bR ε ε0 0 a
      change R (bd 0 ε) a = _ at b
      simp only [hw, e, b, Pi.zero_apply, sub_zero]
    have lim := chainLimit_of damping T hT β κ β1 hκ n V h 0
    simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at lim
    refine (((innerSL ℂ (T.Ω : T.H)).continuous.tendsto _).comp lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε ε0
    exact (key ε ε0).symm

/-- One function in the tube has boundary values for all test functions, also without compact support. -/
theorem exists_fullBoundary {T : Theory} (hT : Core T) (k : ℕ) (V : Fin k → T.L) : ∃ F, DifferentiableOn ℂ F (tube k) ∧
    ∀ h : Fin k → Test, (∀ ε > 0, Integrable fun x : Fin k → E4 => F (bd x ε) * ∏ j, h j (x j)) ∧
      Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, F (bd x ε) * ∏ j, h j (x j)) (𝓝[>] 0)
        (𝓝 ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (V j) (h j)).prod T.Ω : T.H)⟫_ℂ) := by
  obtain ⟨Φ, hΦ⟩ := Recon.Ins.exists_smearing hT.laws V
  obtain ⟨R, -, h⟩ := exists_kernels k
  exact ⟨_, h T hT V Φ hΦ⟩

end Recon

namespace TargetReconstruction.Donor
open Recon

/-- **`FullBoundary`.** The boundary values exist for all test functions. -/
theorem fullBoundary : FullBoundary := by
  intro T hF hs k v F hc h
  obtain ⟨G, dG, bG⟩ := exists_fullBoundary (.of_fields hF hs) k v
  have e : Set.EqOn F G (tube k) := continues_unique hc ⟨dG, fun h _ => (bG h).2⟩
  have e' (ε : ℝ) (ε0 : 0 < ε) : (fun x : Fin k → E4 => F (bd x ε) * ∏ j, h j (x j)) = fun x => G (bd x ε) * ∏ j, h j (x j) :=
    funext fun x => by rw [e (bd_mem x ε0)]
  change (∀ ε > 0, Integrable fun x : Fin k → E4 => F (bd x ε) * ∏ j, h j (x j)) ∧ Tendsto (fun ε : ℝ => ∫ x : Fin k → E4, F (bd x ε) * ∏ j, h j (x j)) _ _
  refine ⟨fun ε ε0 => by rw [e' ε ε0]; exact (bG h).1 ε ε0, (bG h).2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  rw [e' ε ε0]

end TargetReconstruction.Donor
