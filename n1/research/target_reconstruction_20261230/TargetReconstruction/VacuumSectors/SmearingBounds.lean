import TargetReconstruction.VacuumSectors.Nodes
import SchwartzKernel.Basic

namespace TargetReconstruction.Donor
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors SchwartzKernel
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

namespace Smearing

variable {T : GoT.Theory} {ι : Type} {F : ι → Sector T} {good : Set ι}

/-- The energy estimate holds on a fixed set of sectors with common constants. -/
def FieldEstimate (F : ι → Sector T) (good : Set ι) (v : T.L) (k : ℕ) : Prop :=
  ∃ (c : ℝ) (m n : ℕ), 0 ≤ c ∧ ∀ a ∈ good, ∀ (f : Test) w,
    ‖((F a).U.energy k ((F a).field v f w) : (F a).H)‖ ≤
      c * sn m f * ‖((F a).U.energy n w : (F a).H)‖

/-- The common estimates extend from any spanning set by linearity and energy monotonicity. -/
theorem extendField (hp : ∀ a ∈ good, OnePure (F a).theory) {B : Set T.L}
    (span : Submodule.span ℂ B = ⊤) (hb : ∀ b ∈ B, ∀ k, FieldEstimate F good b k)
    (v : T.L) (k : ℕ) : FieldEstimate F good v k := by
  have hv : v ∈ Submodule.span ℂ B := by rw [span]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem b h => exact hb b h k
  | zero => exact ⟨0, 0, 0, le_rfl, fun _ _ _ _ => by simp⟩
  | smul z b _ ih =>
    obtain ⟨c, m, n, c0, h⟩ := ih
    refine ⟨‖z‖ * c, m, n, mul_nonneg (norm_nonneg _) c0, fun a ha f w => ?_⟩
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul, norm_smul]
    rw [mul_assoc ‖z‖ c, mul_assoc ‖z‖]
    exact mul_le_mul_of_nonneg_left (h a ha f w) (norm_nonneg _)
  | add x y _ _ ih jh =>
    obtain ⟨c, m, n, c0, h⟩ := ih
    obtain ⟨d, p, q, d0, j⟩ := jh
    refine ⟨c + d, max m p, max n q, add_nonneg c0 d0, fun a ha f w => ?_⟩
    have sp : (F a).U.SpectrumIn GoT.forwardCone := (hp a ha).relativity.spectrum
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((h a ha f w).trans ?_) ((j a ha f w).trans ?_))
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (sn_mono (le_max_left _ _) _) c0)
        (energy_mono sp (le_max_left _ _) w) (norm_nonneg _) (mul_nonneg c0 (sn_nonneg _ _))
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (sn_mono (le_max_right _ _) _) d0)
        (energy_mono sp (le_max_right _ _) w) (norm_nonneg _) (mul_nonneg d0 (sn_nonneg _ _))

/-- A countable spanning set lets us remove a single measurable null set for all field estimates. -/
theorem goodSet {C : Central T} {F : C.Λ → Sector T} (hL : LabelSpaces T) (laws : FibreLaws C F)
    (pure : ∀ᵐ a ∂C.μ, OnePure (F a).theory) :
    ∃ good : Set C.Λ, MeasurableSet good ∧ C.μ goodᶜ = 0 ∧ (∀ a ∈ good, OnePure (F a).theory) ∧
      ∀ v k, FieldEstimate F good v k := by
  obtain ⟨B, cnt, span⟩ := labels_span hL
  haveI := cnt.to_subtype
  choose N hN using fun b : B => laws.bounded b.1
  choose c s hs using hN
  have all := pure.and (ae_all_iff.mpr fun b : B => ae_all_iff.mpr fun k => hs b k)
  obtain ⟨Z, sub, meas, null⟩ := exists_measurable_superset_of_null (ae_iff.mp all)
  have good {a} (ha : a ∈ Zᶜ) := not_not.mp fun h => ha (sub h)
  have hp : ∀ a ∈ Zᶜ, OnePure (F a).theory := fun _ ha => (good ha).1
  refine ⟨Zᶜ, meas.compl, by rwa [compl_compl], hp, extendField hp span ?_⟩
  intro v hv k
  let b : B := ⟨v, hv⟩
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) (s b k)
  refine ⟨|c b k|, m, k + N b, abs_nonneg _, fun a ha f w => ?_⟩
  exact ((good ha).2 b k f w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) (hm f) (apply_nonneg _ _) (abs_nonneg _)) (norm_nonneg _))

/-- Every power of the shifted energy fixes the vacuum. -/
theorem energyVacuum (h : Fields T) (n : ℕ) : T.U.energy n T.Ω = T.Ω := by
  unfold PoincareRep.energy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.add_apply, momentum_vacuum h, Module.End.one_apply, add_zero, ih]

/-- The estimates multiply along the word, with a common seminorm for all its tests. -/
theorem wordEstimate (hp : ∀ a ∈ good, OnePure (F a).theory)
    (hb : ∀ v k, FieldEstimate F good v k) {k : ℕ} (v : Fin k → T.L) (n : ℕ) :
    ∃ (c : ℝ) (m : ℕ), 0 ≤ c ∧ ∀ a ∈ good, ∀ f : Fin k → Test,
      ‖((F a).U.energy n ((List.ofFn fun j => (F a).field (v j) (f j)).prod (F a).Ω) : (F a).H)‖ ≤
        c * ∏ j, sn m (f j) := by
  induction k generalizing n with
  | zero =>
    refine ⟨1, 0, zero_le_one, fun a ha f => ?_⟩
    have e : (F a).U.energy n (F a).Ω = (F a).Ω := energyVacuum (hp a ha).fields n
    simpa [e] using ((hp a ha).fields.vacuum_norm.le)
  | succ k ih =>
    obtain ⟨c, m, l, c0, h⟩ := hb (v 0) n
    obtain ⟨d, p, d0, j⟩ := ih (fun i => v i.succ) l
    refine ⟨c * d, max m p, mul_nonneg c0 d0, fun a ha f => ?_⟩
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Fin.prod_univ_succ]
    have tail : ∏ i : Fin k, sn p (f i.succ) ≤ ∏ i : Fin k, sn (max m p) (f i.succ) :=
      Finset.prod_le_prod (fun _ _ => sn_nonneg _ _) fun _ _ => sn_mono (le_max_right _ _) _
    rw [mul_mul_mul_comm c d]
    exact (h a ha _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (sn_mono (le_max_left _ _) _) c0)
      ((j a ha _).trans (mul_le_mul_of_nonneg_left tail d0)) (norm_nonneg _) (mul_nonneg c0 (sn_nonneg _ _)))

end Smearing
end
end TargetReconstruction.Donor

