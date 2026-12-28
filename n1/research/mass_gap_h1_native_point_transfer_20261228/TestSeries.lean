import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
/-!
# Absolutely summable series of Schwartz tests

Each weighted derivative admits its own summable majorant. We use the
zero weight to differentiate the series, then restore any polynomial
weight before taking the norm of the tail.
-/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ContDiff
namespace XuGap.NativeSchwartz
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 800000
open SchwartzMap

theorem test_series (a : ℕ → 𝓢(X, ℂ))
    (h : ∀ k n : ℕ, Summable fun i => SchwartzMap.seminorm ℂ k n (a i)) :
    ∃ g : 𝓢(X, ℂ), (∀ x, g x = ∑' i, a i x) ∧
      ∀ k n : ℕ, SchwartzMap.seminorm ℂ k n g ≤ ∑' i, SchwartzMap.seminorm ℂ k n (a i) := by
  let f (i : ℕ) : X → ℂ := a i
  let v (n i : ℕ) := SchwartzMap.seminorm ℂ 0 n (a i)
  have hg : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (a i).smooth ⊤
  have hv : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ → Summable (v n) := fun n _ => h 0 n
  have hd : ∀ (n i : ℕ) (x : X), (n : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ v n i :=
    fun n i x _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (a i) n x
  let G (x : X) := ∑' i, f i x
  have bound (k n : ℕ) (x : X) :
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n G x‖ ≤ ∑' i, SchwartzMap.seminorm ℂ k n (a i) := by
    have hg' := iteratedFDeriv_tsum_apply hg hv hd (k := n) le_top x
    rw [show iteratedFDeriv ℝ n G x = _ from hg']
    have ht := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hd n i x le_top)
      (hv n le_top)
    apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht) (pow_nonneg (norm_nonneg x) k))
    rw [← tsum_mul_left]
    exact (ht.mul_left _).tsum_le_tsum (fun i => SchwartzMap.le_seminorm ℂ k n (a i) x) (h k n)
  let g : 𝓢(X, ℂ) := ⟨G,contDiff_tsum hg hv hd,fun k n => ⟨_,bound k n⟩⟩
  refine ⟨g,fun x => rfl,fun k n => SchwartzMap.seminorm_le_bound ℂ k n g ?_ (bound k n)⟩
  exact tsum_nonneg fun i => apply_nonneg (SchwartzMap.seminorm ℂ k n) (a i)

theorem test_series_limit (a : ℕ → 𝓢(X, ℂ))
    (h : ∀ k n : ℕ, Summable fun i => SchwartzMap.seminorm ℂ k n (a i)) :
    ∃ g : 𝓢(X, ℂ), Tendsto (fun m => ∑ i ∈ Finset.range m, a i) atTop (𝓝 g) := by
  obtain ⟨g,hg,_⟩ := test_series a h
  refine ⟨g, (schwartz_withSeminorms ℂ X ℂ).tendsto_nhds _ _ |>.mpr ?_⟩
  rintro ⟨k,n⟩ ε hε
  filter_upwards [(tendsto_sum_nat_add (fun i => SchwartzMap.seminorm ℂ k n (a i))).eventually
    (gt_mem_nhds hε)] with m hm
  obtain ⟨r,hr,hb⟩ := test_series (fun i => a (i+m))
    (fun j d => (summable_nat_add_iff m).mpr (h j d))
  have eq : (∑ i ∈ Finset.range m, a i) + r = g := by
    ext x
    have hx : Summable (fun i => a i x) :=
      Summable.of_norm_bounded _ (h 0 0) (fun i => SchwartzMap.norm_le_seminorm ℂ (a i) x)
    have heval (s : Finset ℕ) : (∑ i ∈ s, a i) x = ∑ i ∈ s, a i x := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => simp [Finset.sum_insert,hj,ih]
    rw [add_apply,heval,hr,hg]
    exact hx.sum_add_tsum_nat_add m
  change SchwartzMap.seminorm ℂ k n ((∑ i ∈ Finset.range m, a i) - g) < ε
  rw [← eq,sub_add_cancel_left,map_neg_eq_map]
  exact (hb k n).trans_lt hm

#print axioms XuGap.NativeSchwartz.test_series
#print axioms XuGap.NativeSchwartz.test_series_limit
end XuGap.NativeSchwartz
