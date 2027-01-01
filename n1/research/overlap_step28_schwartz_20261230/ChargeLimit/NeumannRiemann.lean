import ChargeLimit.NeumannCompact

/-! Convergence of weighted samples, including rules that vary with the mesh. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}

def sample (r : ℝ) (F : ℝ → Space I → ℝ) (n : ℕ+) :=
  width r n ^ Fintype.card I * ∑ k : Key I n, F (width r n) (point r k)

lemma Jet.integrable (hf : Jet r F f) (hr : 0 < r) :
    IntegrableOn f (domain I r) :=
  ((continuousOn_of_forall_continuousAt hf.cont).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set (radius hr)

lemma tile_fin (r : ℝ) (k : Key I n) : volume (tile r k) < ⊤ := by
  rw [volume_tile]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem Jet.riemann (hf : Jet r F f) (hr : 0 < r) :
    Tendsto (sample r F) atTop (𝓝 (∫ x in domain I r, f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (volume.real (domain I r)+1)
  have hp : 0 < η := by unfold η; positivity
  have ht : volume.real (domain I r) * η < ε := by
    unfold η
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [hf.near hr hp] with n hn
  have hi (k : Key I n) := (hf.integrable hr).mono_set (inside hr k)
  rw [Real.dist_eq,sample,Finset.mul_sum,cover I hr n,
    integral_iUnion_fintype (measurable r) (disjoint I hr n) hi,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans _) ht
  rw [← smul_eq_mul,← setIntegral_const,cover I hr n,
    integral_iUnion_fintype (measurable r) (disjoint I hr n)
      (fun k => integrableOn_const (tile_fin r k).ne)]
  refine Finset.sum_le_sum fun k _ => ?_
  let z := F (width r n) (point r k)
  have hc : IntegrableOn (fun _ => z) (tile r k) := integrableOn_const (tile_fin r k).ne
  have hh := norm_setIntegral_le_of_norm_le_const (f:=fun x => z - f x)
    (tile_fin r k) (C:=η) (fun x hx => by rw [← dist_eq_norm]; exact (hn k x hx).le)
  simpa only [integral_sub hc (hi k),setIntegral_const,Real.norm_eq_abs,smul_eq_mul,
    real_tile hr,mul_comm η,z] using hh

end ChargeLimit.Brascamp.Mesh
