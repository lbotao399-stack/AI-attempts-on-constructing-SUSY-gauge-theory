import PhysicalSector.Tube

/-! The four-point test on the very Euclidean correlators in `IsLatticeLimit`. -/

noncomputable section
open Filter MeasureTheory Set GoT LatticeGap
open scoped Topology
namespace PhysicalSector

variable {F : (Fin 4 → Fin 4 → ℂ) → ℂ} {f : Fin 4 → Test}

theorem euclidean_integrable (hF : DifferentiableOn ℂ F (tube 4)) (hf : TimeOrdered f) :
    Integrable fun x : Fin 4 → E4 => F (euclid x) * ∏ j, f j (x j) := by
  let K := Set.pi Set.univ fun j => tsupport (f j)
  have c : IsCompact K := isCompact_univ_pi fun j => (hf.1 j).isCompact
  have cont : Continuous (euclid (k := 4)) := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    by_cases hm : μ = 0
    · simp only [euclid, hm, if_true]; fun_prop
    · simp only [euclid, hm, if_false]; fun_prop
  have m : Set.MapsTo euclid K (tube 4) :=
    fun x hx => euclid_mem (fun i j hij => hf.2 i j hij _ (hx i trivial) _ (hx j trivial))
  refine (integrableOn_iff_integrable_of_support_subset (s := K) fun x hx j _ => ?_).mp ?_
  · refine subset_tsupport _ fun hz => hx ?_
    change F (euclid x) * ∏ j, f j (x j) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  · refine ContinuousOn.integrableOn_compact c ?_
    exact (hF.continuousOn.comp cont.continuousOn m).mul
      (continuous_finset_prod _ fun j _ => (f j).continuous.comp (continuous_apply j)).continuousOn

theorem shift_euclidean (F : (Fin 4 → Fin 4 → ℂ) → ℂ) {y : Fin 4 → E4} (hy : spatial y)
    (f : Fin 4 → Test) :
    (∫ x : Fin 4 → E4, F (euclid x) * ∏ j, moved f y j (x j)) =
    ∫ x : Fin 4 → E4, translate F y (euclid x) * ∏ j, f j (x j) := by
  rw [← integral_add_right_eq_self _ y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [translate, moved, LatticeGap.Zero.mv_apply, Pi.add_apply, add_sub_cancel_right]
  congr 2
  funext j μ
  by_cases hμ : μ = 0
  · subst μ
    simp only [euclid, if_true, Pi.add_apply, PiLp.add_apply, hy j, add_zero, Complex.ofReal_zero]
  · simp only [euclid, hμ, if_false, Pi.add_apply, PiLp.add_apply, Complex.ofReal_add]

/-- Each sector may have its own vacuum means and own pairings. -/
theorem gaussian_euclidean {T : Theory} (W : Wightman T) (G : GaussFour T)
    {V : Fin 4 → T.L} (hV : ∀ j, V j ∈ T.dim 6)
    (hF : Continues T V F) (hf : TimeOrdered f) {u : Fin 7 → E4} (hu : ∀ i, u i 0 = 0) :
    differences (shifts u) (fun y =>
      ∫ x : Fin 4 → E4, F (euclid x) * ∏ j, moved f y j (x j)) 0 = 0 := by
  have hz : spatial 0 := fun _ => rfl
  have hs := shifts_spatial hu
  have i := differences_integral
    (f := fun y (x : Fin 4 → E4) => translate F y (euclid x) * ∏ j, f j (x j))
    hs hz (fun t _ => euclidean_integrable (translate_diff hF.1 t) hf)
  refine (differences_congr hs hz (fun t ht => shift_euclidean F ht f)).trans ?_
  rw [← i.2]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  change differences _ (fun t => translate F t (euclid x) * ∏ j, f j (x j)) 0 = 0
  rw [differences_mul]
  by_cases e : ∏ j, f j (x j) = 0
  · exact mul_eq_zero_of_right _ e
  · have m (j) : x j ∈ tsupport (f j) :=
      subset_tsupport _ (Finset.prod_ne_zero_iff.mp e j (Finset.mem_univ j))
    have ht := euclid_mem (x := x) fun i j hij => hf.2 i j hij _ (m i) _ (m j)
    exact mul_eq_zero_of_left (gaussian_tube W G hV hF hu ht) _

#print axioms PhysicalSector.euclidean_integrable
#print axioms PhysicalSector.shift_euclidean
#print axioms PhysicalSector.gaussian_euclidean
end PhysicalSector
