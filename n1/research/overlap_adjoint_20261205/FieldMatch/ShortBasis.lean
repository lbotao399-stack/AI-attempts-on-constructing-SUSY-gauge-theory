import ShortDamping
import ShortInward

/-! # Energy growth for a finite expansion modulo all field relations -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

variable {U : Submodule ℂ (Ici (1:ℝ) → H →L[ℂ] H)} {N : ℝ}

def shortAbove (K : ℝ) : Ici (1:ℝ) := ⟨max 1 K,le_max_left (1:ℝ) K⟩

theorem short_coordinate (hs : shortSpace P q U) (hN : 0 ≤ N)
    (x : U) {c : ℝ → ℂ} (h : Tendsto (fun t => shortScale N t * c t) atTop (𝓝 0)) :
    shortPrice (fun t K => c t • x.val (shortAbove K)) := by
  obtain ⟨_,V,hV,hx⟩ := hs x
  obtain ⟨C,n,hC,bound⟩ := short_bound hV
  refine ⟨C,N+1,n,by positivity,hC,?_⟩
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h).eventually
    (ge_mem_nhds zero_lt_one)] with t ht
  intro K hk
  have hc : ‖c t‖ ≤ Real.exp ((N+1)*t) := by
    rw [norm_mul,shortScale,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,
      Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at ht
    exact ht
  rw [← hx,norm_smul,shortRestrict,shortAbove]
  change ‖c t‖ * ‖V (max 1 K)‖ ≤ _
  rw [max_eq_right hk]
  exact (mul_le_mul hc (bound K hk) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

omit [CompleteSpace H] in
theorem short_finite {ι : Type} (F : ι → ℝ → ℝ → H →L[ℂ] H)
    (hf : ∀ i, shortPrice (F i)) (a : Finset ι) :
    shortPrice (fun t K => ∑ i ∈ a, F i t K) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    exact ⟨0,0,0,le_rfl,le_rfl,Eventually.of_forall fun t K _ => by simp⟩
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact short_sum (hf i) ih

theorem short_basis [FiniteDimensional ℂ U] (hs : shortSpace P q U) (hN : 0 ≤ N)
    (v : ℝ → U)
    (h : ∀ L : Module.Dual ℂ U, Tendsto (fun t => L (shortScale N t • v t)) atTop (𝓝 0)) :
    shortPrice (fun t K => (v t).val (shortAbove K)) := by
  let b := Module.finBasis ℂ U
  let F := fun i t K => b.coord i (v t) • (b i).val (shortAbove K)
  have good (i) : shortPrice (F i) := by
    apply short_coordinate hs hN
    simpa only [map_smul,smul_eq_mul] using h (b.coord i)
  have eq : (fun t K => ∑ i, F i t K) = (fun t K => (v t).val (shortAbove K)) := by
    funext t K
    let f : U →ₗ[ℂ] H →L[ℂ] H := (LinearMap.proj (shortAbove K)).comp U.subtype
    have e := congrArg f (b.sum_repr (v t))
    simp only [map_sum,map_smul] at e
    exact e
  rw [← eq]
  exact short_finite F good Finset.univ

#print axioms XuGap.EnergyUnits.short_coordinate
#print axioms XuGap.EnergyUnits.short_finite
#print axioms XuGap.EnergyUnits.short_basis

end EnergyUnits
end XuGap
