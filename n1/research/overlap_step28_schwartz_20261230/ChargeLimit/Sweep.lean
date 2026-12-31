import ChargeLimit.SectorCluster
import ChargeLimit.VacuumRank

/-! A finite average that is literally a sum of compact translation
differences away from the input. Two limits (quadrature, then radius)
give the projection onto the unique vacuum in any basic sector. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Cells Ordered Spectral Realization

def weightAt (j : ℕ) (a : X) := ∫ x in (nodes j) ⁻¹' {a}, tile standard x

def sweep (v : Formal) (n j : ℕ) :=
  ∑ a ∈ (nodes j).range, weightAt j a • motion (Rep.wide n a) 1 v

lemma sweep_compact {v : Formal} (hv : v ∈ compactSums) (n j : ℕ) :
    sweep v n j ∈ compactSums :=
  compactSums.sum_mem fun _ _ => compactSums.smul_mem _ (compact_motion _ _ hv)

lemma weights_sum (j : ℕ) : ∑ a ∈ (nodes j).range, weightAt j a = 1 := by
  have he := simple_sum (nodes j) (tile standard) (fun _ => (1:ℂ))
  simpa only [weightAt,smul_eq_mul,mul_one,tile_integral] using he

lemma sweep_difference (v : Formal) (n j : ℕ) : v - sweep v n j ∈ differences := by
  have he : ∑ a ∈ (nodes j).range, weightAt j a • v = v := by
    rw [← Finset.sum_smul,weights_sum,one_smul]
  have hd : sweep v n j - v ∈ differences := by
    unfold sweep
    rw [show (∑ a ∈ (nodes j).range, weightAt j a • motion (Rep.wide n a) 1 v) - v =
      ∑ a ∈ (nodes j).range, weightAt j a • (motion (Rep.wide n a) 1 v - v) by
        simp only [smul_sub,Finset.sum_sub_distrib,he]]
    exact differences.sum_mem fun a _ => differences.smul_mem _ (Submodule.subset_span
      ⟨Rep.wide n a,v,rfl⟩)
  simpa only [neg_sub] using differences.neg_mem hd

def radiusSquare (m : Word → ℂ) (v : Formal) (n : ℕ) :=
  limUnder atTop fun j => square m (sweep v n j)

def sweepCost : ℝ := (∫ x, ‖tile standard x‖)^2

variable {T : QuantumTheory} (W : SectorBase T)

lemma square_eval (v : Formal) : square (vacuumNumber (kinBase W)) v =
    ‖evaluation (kinBase W) v‖^2 :=
  (congrArg Complex.re (Realization.pairing (kinBase W) v v).symm).trans
    (inner_self_eq_norm_sq (𝕜:=ℂ) _)

lemma sweep_eval (v : Formal) (n j : ℕ) : evaluation (kinBase W) (sweep v n j) =
    ∫ x, tile standard x • ((translations W).widen n).U (nodes j x) (evaluation (kinBase W) v) := by
  simp only [sweep,weightAt,map_sum,map_smul,Realization.move]
  exact simple_sum (nodes j) (tile standard)
    (fun a => ((translations W).widen n).U a (evaluation (kinBase W) v))

lemma sweep_bound (v : Formal) (n j : ℕ) :
    ‖square (vacuumNumber (kinBase W)) (sweep v n j)‖ ≤
      sweepCost * square (vacuumNumber (kinBase W)) v := by
  rw [square_eval W,square_eval W,Real.norm_of_nonneg (sq_nonneg _),sweepCost,
    ← mul_pow,sweep_eval W]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul,LinearIsometryEquiv.norm_map,integral_mul_const,le_refl]

lemma sweep_tend (v : Formal) (n : ℕ) :
    Tendsto (fun j => square (vacuumNumber (kinBase W)) (sweep v n j)) atTop
      (𝓝 (‖(translations W).average (tile standard) n (evaluation (kinBase W) v)‖^2)) := by
  simp_rw [square_eval W,sweep_eval W]
  let u := evaluation (kinBase W) v
  let f := tile standard
  let g (x : X) := ((translations W).widen n).U x u
  have hc : Continuous g := ((translations W).widen n).cont u
  suffices Tendsto (fun j => ∫ x, f x • g (nodes j x)) atTop (𝓝 (∫ x, f x • g x)) from
    this.norm.pow 2
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * ‖u‖)
    (fun j => (f.continuous.stronglyMeasurable.smul
      (hc.comp_stronglyMeasurable (nodes j).stronglyMeasurable)).aestronglyMeasurable)
    (f.integrable.norm.mul_const _) (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_smul,show ‖g (nodes j x)‖ = ‖u‖ from LinearIsometryEquiv.norm_map _ _]
  · exact tendsto_const_nhds.smul ((hc.tendsto x).comp (nodes_tend x))

end ChargeLimit.GNS
