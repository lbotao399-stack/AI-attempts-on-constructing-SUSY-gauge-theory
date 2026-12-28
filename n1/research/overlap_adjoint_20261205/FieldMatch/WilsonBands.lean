import WilsonFinite
import HeatLimit

/-!
# One coefficient vector from independent finite band approximations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : ℝ → E →ₗ[ℂ] H} {w : ℝ → H} {C : ℝ}

omit [CompleteSpace H] in
theorem wilson_nested_norm {i j : ℝ} (hi : 0 < i) (hj : i ≤ j)
    (proj : ∀ i j, 0 < i → i ≤ j → S.cut i (w j) = w i) :
    ‖w i‖ ≤ ‖w j‖ := by
  rw [← proj i j hi hj]
  exact ((S.cut i).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (S.cut_band i).contraction)

theorem wilson_nested_limit (proj : ∀ i j, 0 < i → i ≤ j → S.cut i (w j) = w i)
    (hw : ∀ᶠ j : ℕ in atTop, ‖w (j+1)‖ ≤ C) :
    ∃ v, ‖v‖ ≤ C ∧ ∀ i, 0 < i → S.cut i v = w i := by
  let f (i : ℝ) := ‖w (max 1 i)‖
  have mon : Monotone f := fun i j hij => wilson_nested_norm (by positivity)
    (max_le_max le_rfl hij) proj
  have bound (i : ℝ) : f i ≤ C := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 i)
    obtain ⟨j,hj,hle⟩ := (hw.and (eventually_ge_atTop n)).exists
    have e : max 1 i ≤ (j:ℝ)+1 :=
      (hn.le.trans (Nat.cast_le.mpr hle)).trans (le_add_of_nonneg_right zero_le_one)
    exact (wilson_nested_norm (by positivity) e proj).trans hj
  have up : BddAbove (Set.range f) := ⟨C,forall_mem_range.mpr bound⟩
  have lim : Tendsto (fun i => ‖w i‖) atTop (𝓝 (⨆ i, f i)) := by
    refine (tendsto_atTop_ciSup mon up).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with i hi
    simp only [f,max_eq_right hi]
  obtain ⟨v,hv,h⟩ := heat_vector_limit w proj (lim.pow 2)
  have a : 0 ≤ ⨆ i, f i := (norm_nonneg _).trans (le_ciSup up 1)
  exact ⟨v,(le_of_sq_le_sq hv.le a).trans (ciSup_le bound),h⟩

theorem wilson_nested_fit
    (proj : ∀ i j, 0 < i → i ≤ j → S.cut i (w j) = w i)
    (pf : ∀ i j, 0 < i → i ≤ j → ∀ u, S.cut i (F j u) = F i u)
    (hw : ∀ᶠ j : ℕ in atTop, ∃ u, ‖w (j+1) - F (j+1) u‖ ≤ C) :
    ∃ u v, ‖v‖ ≤ C ∧ ∀ i, 0 < i → S.cut i v = w i - F i u := by
  let k (i : ℕ) : ℝ := i+1
  have pos (i) : 0 < k i := by unfold k; positivity
  have mono : Monotone k := fun _ _ h => add_le_add_right (Nat.cast_le.mpr h) (1:ℝ)
  have nested (u : E) (i j : ℝ) (hi : 0 < i) (h : i ≤ j) :
      S.cut i (w j - F j u) = w i - F i u := by
    rw [map_sub,proj _ _ hi h,pf _ _ hi h u]
  have ker (i j) (h : i ≤ j) : LinearMap.ker (F (k j)) ≤ LinearMap.ker (F (k i)) := by
    intro u hu
    rw [LinearMap.mem_ker,← pf _ _ (pos i) (mono h) u,LinearMap.mem_ker.mp hu,map_zero]
  obtain ⟨u,hu⟩ := wilson_finite (fun i => F (k i)) (fun i => w (k i)) C ker
    (fun i j h x => wilson_nested_norm (w := fun d => w d - F d x) (pos i)
      (mono h) (nested x)) hw
  exact ⟨u,wilson_nested_limit (w := fun i => w i - F i u) (nested u) (Eventually.of_forall hu)⟩

#print axioms XuGap.EnergyUnits.wilson_nested_norm
#print axioms XuGap.EnergyUnits.wilson_nested_limit
#print axioms XuGap.EnergyUnits.wilson_nested_fit

end EnergyUnits
end XuGap
