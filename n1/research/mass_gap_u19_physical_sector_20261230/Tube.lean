import PhysicalSector.Gaussian
import PhysicalSector.Transport

/-! Pass from ordered real-time words to the Euclidean tube, without interchanging
a boundary limit with the sector integral. -/

noncomputable section
open Filter MeasureTheory Set GoT LatticeGap Complex
open scoped Topology
namespace PhysicalSector

variable {F : (Fin 4 → Fin 4 → ℂ) → ℂ} {T : Theory} {V : Fin 4 → T.L}

def translate (F : (Fin 4 → Fin 4 → ℂ) → ℂ) (y : Fin 4 → E4)
    (z : Fin 4 → Fin 4 → ℂ) : ℂ := F (fun j μ => z j μ + (y j μ : ℂ))

theorem translate_diff (hF : DifferentiableOn ℂ F (tube 4)) (y : Fin 4 → E4) :
    DifferentiableOn ℂ (translate F y) (tube 4) := by
  refine hF.comp (f := fun z : Fin 4 → Fin 4 → ℂ => z + fun j μ => (y j μ : ℂ))
    (differentiable_id.add_const _).differentiableOn ?_
  intro z hz i j hij
  simpa only [Pi.add_apply, sub_im, add_im, ofReal_im, add_zero] using hz i j hij

theorem translated_boundary (hf : Continues T V F) (h : Fin 4 → Test)
    (hh : ∀ j, HasCompactSupport (h j)) (y : Fin 4 → E4) :
    Tendsto (fun ε : ℝ => ∫ x : Fin 4 → E4,
      translate F y (pt x (ε * I)) * ∏ j, h j (x j))
      (𝓝[>] 0) (𝓝 (moment T V (moved h y))) := by
  have b := hf.2 (moved h y) fun j => LatticeGap.Zero.mv_supp _ (hh j)
  refine b.congr fun ε => ?_
  rw [← integral_add_right_eq_self _ y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [translate, moved, LatticeGap.Zero.mv_apply, Pi.add_apply, add_sub_cancel_right]
  congr 2
  funext j μ
  by_cases hμ : μ = 0
  · simp [pt, hμ]; ring
  · simp [pt, hμ]

theorem tube_integrable (hF : DifferentiableOn ℂ F (tube 4)) (h : Fin 4 → Test)
    (hh : ∀ j, HasCompactSupport (h j)) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : Fin 4 → E4 => F (pt x (ε * I)) * ∏ j, h j (x j) := by
  refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_
    (continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)))
    (HasCompactSupport.mul_left ?_)
  · exact hF.continuousOn.comp_continuous
      (pt_cont.comp (f := fun x : Fin 4 → E4 => (x, (ε * I : ℂ))) (by fun_prop))
      fun x => pt_mem x (by simpa [upper] using hε)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j =>
      (hh j).isCompact) fun x hx j _ => subset_tsupport _ fun h' => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ j) h'

theorem difference_diff (hF : DifferentiableOn ℂ F (tube 4))
    (l : List (Fin 4 → E4)) (y : Fin 4 → E4) :
    DifferentiableOn ℂ (fun z => differences l (fun t => translate F t z) y) (tube 4) := by
  induction l generalizing y with
  | nil => exact translate_diff hF y
  | cons a l ih => exact (ih y).sub (ih (y + a))

theorem gaussian_tube (W : Wightman T) (G : GaussFour T) (hV : ∀ j, V j ∈ T.dim 6)
    (hf : Continues T V F) {u : Fin 7 → E4} (hu : ∀ i, u i 0 = 0)
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ tube 4) :
    differences (shifts u) (fun t => translate F t z) 0 = 0 := by
  refine tube_unique (difference_diff hf.1 (shifts u) 0) (fun h hh => ?_) hz
  have sp : spatial 0 := fun _ => rfl
  have e := differences_limit (l := shifts u)
      (f := fun ε : ℝ => fun t => ∫ x : Fin 4 → E4, translate F t (pt x (ε * I)) * ∏ j, h j (x j))
      (g := fun t => moment T V (moved h t))
      (shifts_spatial hu) sp (fun t _ => translated_boundary hf h hh t)
  rw [gaussian_boundary W G hV h hh] at e
  refine e.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have i := differences_integral
    (f := fun t (x : Fin 4 → E4) => translate F t (pt x (ε * I)) * ∏ j, h j (x j))
    (shifts_spatial hu) sp (fun t _ => tube_integrable (translate_diff hf.1 t) h hh hε)
  exact i.2.symm.trans (integral_congr_ae (Eventually.of_forall fun x => differences_mul _ _ _ _))

#print axioms PhysicalSector.translate
#print axioms PhysicalSector.translate_diff
#print axioms PhysicalSector.translated_boundary
#print axioms PhysicalSector.tube_integrable
#print axioms PhysicalSector.difference_diff
#print axioms PhysicalSector.gaussian_tube
end PhysicalSector
