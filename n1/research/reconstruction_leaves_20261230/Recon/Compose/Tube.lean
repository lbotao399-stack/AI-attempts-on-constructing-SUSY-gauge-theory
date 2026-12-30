import Recon.Compose.Kernels

/-! # `TubeFunction` from its nodes -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

theorem Core.of_fields {T : Theory} (h : Fields T) (s : T.U.SpectrumIn forwardCone) : Core T :=
  ⟨h.vacuum_norm, h.vacuum_trans, ⟨h.field_bound, h.field_star, h.field_der, h.field_trans⟩, s⟩

/-- No points. -/
theorem tube_zero : ∃ Ψ : (Fin 0 → Test) → 𝓢(Fin 0 → E4, ℂ), ∀ T : Theory, Core T →
    ∀ (V : Fin 0 → T.L) (Φ : 𝓢(Fin 0 → E4, ℂ) →L[ℂ] T.H), IsSmearing T V Φ → ∃ G, Continues T V G ∧
      ∀ f, TimeOrdered f → ∫ x, G (euclid x) * ∏ j, f j (x j) = ⟪(T.Ω : T.H), Φ (Ψ f)⟫_ℂ := by
  have e : ∃ P : 𝓢(Fin 0 → E4, ℂ), ∀ x, P x = 1 :=
    ⟨{ toFun := fun _ => 1
       smooth' := contDiff_const
       decay' := fun k n => ⟨‖(0 : Fin 0 → E4)‖ ^ k * ‖iteratedFDeriv ℝ n (fun _ : Fin 0 → E4 => (1 : ℂ)) 0‖, fun x => by
        rw [Subsingleton.elim x 0]⟩ }, fun _ => rfl⟩
  obtain ⟨P, hP⟩ := e
  have v : (volume : Measure (Fin 0 → E4)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac _
  refine ⟨fun _ => P, fun T hT V Φ hΦ => ⟨fun _ => 1, ⟨differentiableOn_const _, fun h _ => ?_⟩, fun f _ => ?_⟩⟩
  · simp [v, hT.vacuum_norm, inner_self_eq_norm_sq_to_K]
  · rw [hΦ f P (by simp [hP])]
    simp [v, hT.vacuum_norm, inner_self_eq_norm_sq_to_K]

section
variable {n : ℕ}

theorem boundary_shift {R : (Fin (n + 1) → Fin 4 → ℂ) → 𝓢(Fin (n + 1) → E4, ℂ)} {ρ : Test} {κ : ℝ → Test}
    (hR : ∀ ε > 0, ∀ x y : Fin (n + 1) → E4, R (bd x ε) y =
      ρ (y 0) * ∏ j : Fin n, κ ε ((y j.succ - x j.succ) - (y j.castSucc - x j.castSucc))) {ε : ℝ} (h : 0 < ε) (x : Fin (n + 1) → E4) :
    R (bd x ε) = tr (fun _ => -x 0) (tr x (R (bd 0 ε))) := by
  ext y
  simp only [SchwartzMap.compSubConstCLM_apply, hR ε h, Pi.sub_apply, Pi.zero_apply]
  congr 1
  · congr 1; abel
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; abel

theorem compact_prod {k : ℕ} {f : Fin k → Test} (h : ∀ j, HasCompactSupport (f j)) :
    HasCompactSupport fun x : Fin k → E4 => ∏ j, f j (x j) :=
  HasCompactSupport.intro (K := Set.univ.pi fun j => tsupport (f j)) (isCompact_univ_pi h) fun x hx => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport hj)

theorem ordered_mem {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) {x : Fin k → E4}
    (hx : x ∈ Set.univ.pi fun j => tsupport (f j)) : euclid x ∈ tube k :=
  euclid_mem fun i j ij => h.2 i j ij _ (hx i trivial) _ (hx j trivial)

theorem euclid_cont {k : ℕ} : Continuous (euclid : (Fin k → E4) → _) := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  by_cases h : μ = 0
  · simp only [euclid, h, if_true]; fun_prop
  · simp only [euclid, h, if_false]; fun_prop

/-- The kernels integrated over Euclidean points. -/
theorem euclid_family (hI : FamilyIntegral) {R : (Fin (n + 1) → Fin 4 → ℂ) → 𝓢(Fin (n + 1) → E4, ℂ)}
    (cR : ContinuousOn R (tube (n + 1))) {f : Fin (n + 1) → Test} (hf : TimeOrdered f) :
    ∃ F : 𝓢(Fin (n + 1) → E4, ℂ), ∀ w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ, ∫ x, (∏ j, f j (x j)) * w (R (euclid x)) = w F := by
  let G : (Fin (n + 1) → E4) → 𝓢(Fin (n + 1) → E4, ℂ) := fun x => (∏ j, f j (x j)) • R (euclid x)
  have cp : Continuous fun x : Fin (n + 1) → E4 => ∏ j, f j (x j) :=
    continuous_finset_prod _ fun j _ => (f j).continuous.comp (continuous_apply j)
  set K : Set (Fin (n + 1) → E4) := Set.univ.pi fun j => tsupport (f j) with hK
  have cK : IsCompact K := isCompact_univ_pi hf.1
  have out (x) (hx : x ∉ K) : G x = 0 := by
    simp only [hK, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    have e : f j (x j) = 0 := image_eq_zero_of_nmem_tsupport hj
    exact smul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) e) _
  have cG : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : euclid x ∈ tube (n + 1)
    · exact cp.continuousAt.smul (ContinuousAt.comp (cR.continuousAt (tube_open.mem_nhds hx)) euclid_cont.continuousAt)
    · have : x ∉ K := fun h => hx (ordered_mem hf h)
      have z : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [cK.isClosed.isOpen_compl.mem_nhds this] with y hy using out y hy
      exact continuousAt_const.congr z.symm
  have sG (k m : ℕ) : Integrable fun x => SchwartzMap.seminorm ℂ k m (G x) := by
    refine Continuous.integrable_of_hasCompactSupport (((schwartz_withSeminorms ℂ _ ℂ).continuous_seminorm (k, m)).comp cG)
      (HasCompactSupport.intro cK fun x hx => ?_)
    rw [out x hx, map_zero]
  obtain ⟨F, -, hF⟩ := hI (n + 1) G cG sG
  exact ⟨F, fun w => by rw [← hF w]; simp only [G, map_smul, smul_eq_mul]⟩

end

theorem tubeCore_of_nodes (hP : ProductFunction) (hI : FamilyIntegral) (hX : Exchange) (hK : Kernels) (hS : CommonShift) (hN : Insertion)
    (hL : ChainLimit) : TubeCore := by
  intro k
  rcases k with _ | n
  · exact tube_zero
  obtain ⟨β, β1, κ, hκ, ρ, ρ1, hR⟩ := hK
  obtain ⟨R, cR, dR, bR⟩ := hR n
  classical
  refine ⟨fun f => if h : TimeOrdered f then (euclid_family hI cR h).choose else 0, fun T hT V Φ hΦ => ?_⟩
  let w : 𝓢(Fin (n + 1) → E4, ℂ) →L[ℂ] ℂ := (innerSL ℂ (T.Ω : T.H)).comp Φ
  have hw (P) : w P = ⟪(T.Ω : T.H), Φ P⟫_ℂ := rfl
  refine ⟨fun z => w (R z), ⟨dR w, fun h hh => ?_⟩, fun f hf => ?_⟩
  · obtain ⟨P, hPx⟩ := hP (n + 1) h
    have key (ε : ℝ) (ε0 : 0 < ε) : ∫ x : Fin (n + 1) → E4, w (R (bd x ε)) * ∏ j, h j (x j) =
        ⟪(T.Ω : T.H), (chain T n V h fun _ => κ ε : T.H)⟫_ℂ := by
      have a (x : Fin (n + 1) → E4) : w (R (bd x ε)) * ∏ j, h j (x j) = P x * w (tr x (R (bd 0 ε))) := by
        rw [boundary_shift bR ε0 x, hw, hS T hT V Φ hΦ, ← hw, hPx, mul_comm]
      simp only [a]
      rw [hX (n + 1) w P (R (bd 0 ε)), ← hN T hT n V h (fun _ => κ ε) ρ ρ1]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      have e := hΦ (fun j => SchwartzMap.compSubConstCLM ℂ (a j) (h j)) (tr a P) fun x => by
        simp only [SchwartzMap.compSubConstCLM_apply, hPx, Pi.sub_apply]
      have b := bR ε ε0 0 a
      change R (bd 0 ε) a = _ at b
      simp only [hw, e, b, Pi.zero_apply, sub_zero]
    have lim := (hL T hT β κ β1 hκ n V h 0)
    simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at lim
    refine (((innerSL ℂ (T.Ω : T.H)).continuous.tendsto _).comp lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε ε0
    exact (key ε ε0).symm
  · simp only [dif_pos hf]
    rw [← hw, ← (euclid_family hI cR hf).choose_spec w]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

/-- **The leaf** from its nodes. -/
theorem tubeFunction_of_nodes (hC : TubeCore) : TubeFunction := fun k => by
  obtain ⟨Ψ, h⟩ := hC k
  exact ⟨Ψ, fun T hF hs V Φ hΦ => h T (.of_fields hF hs) V Φ hΦ⟩

end Recon
