import TargetReconstruction.ChargeExtension.Nodes
import TargetReconstruction.ChargeDomain.Closed

namespace TargetReconstruction.Extension
open Filter Charge
open scoped Topology
noncomputable section

namespace Extend

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : T.domain →ₗ[ℂ] T.domain}

/-- Compactly supported words approximate a smooth vector at any given energy power. -/
theorem approx (h : Wightman o T) (r : Regular T) (he : IsEnergy T E)
    (ψ : T.domain) (m : ℕ) :
    ∃ x : Algebra.Core T, ‖coord E m (ψ - x.val)‖ < 1 / ((m : ℝ) + 1) := by
  obtain ⟨F, hF, _, hd⟩ := r.bounds
  have eq : F = E := LinearMap.ext fun φ => Subtype.ext ((hF φ).trans (he φ).symm)
  subst F
  let Ω : T.domain := ⟨T.vacuum, h.vacuum_mem⟩
  obtain ⟨χ, hχ, hlt⟩ := hd Ω rfl ψ m (1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⟨χ, ?_⟩, hlt⟩
  refine (Submodule.span_le.mpr ?_) hχ
  rintro _ ⟨w, _, rfl⟩
  exact Submodule.subset_span ⟨w, Ω, rfl, fun _ _ => trivial, rfl⟩

/-- A single sequence of word vectors approximates a smooth vector in every energy norm. -/
theorem diagonal (h : Wightman o T) (r : Regular T) (he : IsEnergy T E) (ψ : T.domain) :
    ∃ x : ℕ → Algebra.Core T, ∀ k, Tendsto (fun m => coord E k (x m).val) atTop
      (𝓝 (coord E k ψ)) := by
  choose x hx using approx h r he ψ
  refine ⟨x, fun k => ?_⟩
  have ht : Tendsto (fun m => coord E k (ψ - (x m).val)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (increasing h r he _ hm).trans (hx m).le
  simpa only [map_sub, sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := coord E k ψ)).sub ht

variable {A : Algebra.Core T →ₗ[ℂ] Algebra.Core T}

omit [AddCommGroup V] [Module ℂ V] in
/-- Each output coordinate factors continuously through the next input coordinate. -/
theorem coordinate_factor
    (ha : ∀ k (x : Algebra.Core T), ‖coord E k (A x).val‖ ≤ 2 * ‖coord E (k+1) x.val‖)
    (k : ℕ) :
    ∃ L : T.H →L[ℂ] T.H, ∀ x : Algebra.Core T,
      L (coord E (k+1) x.val) = coord E k (A x).val := by
  let j := (T.words Set.univ).subtype
  exact factor ((coord E k).comp (j.comp A)) ((coord E (k+1)).comp j) ⟨2, ha k⟩

/-- The limiting coordinates belong to a single smooth vector and retain the bounds. -/
theorem realize (h : Wightman o T) (r : Regular T) (he : IsEnergy T E)
    (ha : ∀ k (x : Algebra.Core T), ‖coord E k (A x).val‖ ≤ 2 * ‖coord E (k+1) x.val‖)
    (L : ℕ → T.H →L[ℂ] T.H)
    (hl : ∀ k (x : Algebra.Core T), L k (coord E (k+1) x.val) = coord E k (A x).val)
    (ψ : T.domain) :
    ∃ φ : T.domain, (φ : T.H) = L 0 (coord E 1 ψ) ∧
      ∀ k, ‖coord E k φ‖ ≤ 2 * ‖coord E (k+1) ψ‖ := by
  obtain ⟨x, hx⟩ := diagonal h r he ψ
  let y := fun k => L k (coord E (k+1) ψ)
  have ht (k : ℕ) : Tendsto (fun m => coord E k (A (x m)).val) atTop (𝓝 (y k)) :=
    (((L k).continuous.tendsto _).comp (hx (k+1))).congr fun m => hl k (x m)
  have hy : y ∈ Set.range (fun φ k => coord E k φ) := by
    have hp : Tendsto (fun m k => coord E k (A (x m)).val) atTop (𝓝 y) :=
      tendsto_pi_nhds.mpr ht
    exact (closed_coords h r he).mem_of_tendsto hp (.of_forall fun m => ⟨(A (x m)).val, rfl⟩)
  obtain ⟨φ, hφ⟩ := hy
  refine ⟨φ, (coord_zero E φ).symm.trans (congrFun hφ 0), fun k => ?_⟩
  have hk : coord E k φ = y k := congrFun hφ k
  rw [hk]
  exact le_of_tendsto_of_tendsto (ht k).norm ((hx (k+1)).norm.const_mul 2)
    (.of_forall fun m => ha k (x m))

end Extend

/-- A linear map on words with the energy bounds extends to the smooth domain with the same bounds. -/
theorem extendNode : ExtendNode := by
  intro V _ _ o T E h r he A ha
  choose L hl using Extend.coordinate_factor (E := E) (A := A) ha
  choose f hf hb using Extend.realize h r he ha L hl
  let B : T.domain →ₗ[ℂ] T.domain :=
    { toFun := f
      map_add' := by
        intro ψ χ
        apply Subtype.ext
        simp only [Submodule.coe_add, hf, map_add]
      map_smul' := by
        intro c ψ
        apply Subtype.ext
        simp only [RingHom.id_apply, Submodule.coe_smul, hf, map_smul] }
  refine ⟨B, fun x => ?_, fun k ψ => hb ψ k⟩
  exact Subtype.ext ((hf x.val).trans ((hl 0 x).trans (coord_zero E (A x).val)))

end
end TargetReconstruction.Extension
