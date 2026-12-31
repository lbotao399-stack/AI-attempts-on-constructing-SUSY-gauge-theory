import TargetReconstruction.Statements.ConservedFromBreaking
import TargetReconstruction.TargetCutoffs.Algebra
import TargetReconstruction.TargetCutoffs.Wrapped
import TargetReconstruction.TargetCutoffs.Smeared
import Step08ActualFineFaceReadReflection

/-! # Reading the current from the rows of the renormalization matrix -/

namespace TargetReconstruction
open Matrix Complex Filter Paper
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {N : ℕ+}
variable {Z : Matrix Field Field ℂ} {z y z' y' : ℂ} {α : Fin 4}

/-- Linear functionals transfer the row identity to vector-valued fields. -/
private lemma rows_apply (h : RowsRead Z z y z' y' α) (μ : Fin 4) (X : Field → V)
    (hX : ∀ ρ σ s, X (.strength ρ σ s) = -X (.strength σ ρ s)) :
    (-I) • (∑ ρ, ∑ σ, ∑ s, structures z y μ ρ σ α s • ∑ m, Z (.strength ρ σ s) m • X m) =
      ∑ ρ, ∑ σ, ∑ s, structures z' y' μ ρ σ α s • X (.strength ρ σ s) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro r
  rw [map_sub, sub_eq_zero]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact h μ (fun m => r (X m)) fun ρ σ s => (congrArg r (hX ρ σ s)).trans (map_neg r _)

private lemma strength_antisymm (x : Lattice N) (U : GaugeField (N*2)) (ρ σ s : Fin 4) :
    latticeField x U (.strength ρ σ s) = -latticeField x U (.strength σ ρ s) := by
  have hp : plaquette U (fineSite x) ρ σ = (plaquette U (fineSite x) σ ρ)⁻¹ := by
    symm
    rw [plaquette, plaquette, _root_.mul_inv_rev, inv_inv]
  simp only [latticeField, fieldStrength, hp, su2_pauli_trace_inv_actual, neg_div,
    neg_smul, Finset.sum_neg_distrib]

private lemma field_flow (F : SiteFields o N) (j : (Field → ℂ) →ₗ[ℂ] V)
    (hF : F.IsTarget (timed j) Z) (h : RowsRead Z z y z' y' α) (μ : Fin 4)
    (x : Lattice N) (U : GaugeField (N*2)) :
    F.φ (flow j z y α μ) x U = SmearedWard.mixed z' y' x μ α U := by
  unfold SiteFields.IsTarget at hF
  simp only [flow_eq, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, unit, hF]
  rw [rows_apply h μ (latticeField x U) (strength_antisymm x U)]
  simp only [structures, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, SmearedWard.mixed, Paper.current, Finset.smul_sum, smul_smul]

/-- Expand only the last observable, preserving the order of the word. -/
private lemma value_beside (F : SiteFields o N) {d β : ℝ} {c : SU2 → ℝ} (hd : 0 < d)
    (hc : IsCutoff c) (w : Word V) (v : V) {f : Test} (hf : Central d f) :
    F.value d β c (w ++ [(v, f)]) = F.beside d β c 4 w f (F.φ v) := by
  obtain ⟨E, hE, -⟩ := linearExpectation N β c hc
  let A : Lattice N → Observables N := fun x => ⟨F.φ v x, F.tame v x⟩
  let weight := fun x : Lattice N => ((d / N : ℝ) : ℂ)^4 * f (position (d / N) x)
  have expand : F.observable d v f = ∑ x, weight x • A x := by
    apply Subtype.ext
    change F.smeared d v f = (Observables N).val _
    rw [map_sum]
    funext U
    rw [SiteFields.smeared, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨he, ho⟩ := wrappedBox N d x f hd hf
    rw [he, ho, zero_smul, add_zero, ← mul_smul]
    rfl
  rw [F.value_eq d β c E hE, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, expand, Finset.mul_sum, map_sum, SiteFields.beside]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, hE]
  apply congrArg (weight x * ·)
  apply congrArg (expectation β c)
  funext U
  let ev := (Pi.evalAlgHom ℂ (fun _ : GaugeField (N*2) => Grassmann N) U).comp (Observables N).val
  change ev ((w.map fun e => F.observable d e.1 e.2).prod * A x) = _
  rw [map_mul, map_list_prod, List.map_map]
  rfl

/-- The two expressions for the smeared current agree at every cutoff. -/
theorem currentReadFromRows : CurrentReadFromRows := by
  intro V _ _ o j d c β N F Z z y zz yy hd hc hF h α μ w f _ hf
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  refine (sub_eq_zero.mpr ?_).symm
  rw [value_beside (F n) hd hc w _ hf]
  exact congrArg ((F n).beside d (β n) c 4 w f)
    (funext fun x => funext fun U => field_flow (F n) j (hF n) (h n α) μ x U)

end
end TargetReconstruction
