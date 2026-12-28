import LocalBounds.RadialWord
/-! Stability of the common energy order on every compact interval
of log radii. Neither an asymptotic estimate nor a Wilson expansion
is involved at this stage. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}
variable {Y : ℝ → ℕ → H →L[ℂ] H} {R : ℝ → ℕ → Ops D} {J : Set ℕ}
variable {T : ℝ → ℕ → Ops D}

def Compose.windowOrders (s : Sector D) (R : ℝ → ℕ → Ops D) : Prop :=
  ∃ (n : ℕ) (Y : ℝ → ℕ → OpH), (∀ t, integerLimit s (R t) (Y t)) ∧ boundedWindows Y n

theorem Compose.window_sum (a : windowOrders s R) (b : windowOrders s T) :
    windowOrders s (fun t j => R t j + T t j) := by
  obtain ⟨n,U,lim,u⟩ := a
  obtain ⟨d,V,lim',v⟩ := b
  refine ⟨max n d,fun t => U t + V t,?_,?_⟩
  · intro t k
    exact ((lim t k).add (lim' t k)).congr (fun _ => (map_add _ _ _).symm)
  intro x hx
  obtain ⟨M,hM⟩ := bounded_raise u (le_max_left n d) x hx
  obtain ⟨N,hN⟩ := bounded_raise v (le_max_right n d) x hx
  refine ⟨M+N,fun t ht => ⟨add_nonneg (hM t ht).1 (hN t ht).1,fun k => ?_⟩⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hM t ht).2 k) ((hN t ht).2 k))

theorem Compose.window_scalar (a : windowOrders s R) (c : ℝ → ℂ) (hc : Continuous c) :
    windowOrders s (fun t j => c t • R t j) := by
  obtain ⟨n,U,lim,u⟩ := a
  refine ⟨n,fun t => c t • U t,?_,?_⟩
  · intro t k
    exact ((lim t k).const_smul (c t)).congr (fun _ => (map_smul _ _ _).symm)
  intro x hx
  obtain ⟨M,hM⟩ := u x hx
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=-x) (b:=x)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|K| * M,fun t ht => ⟨mul_nonneg (abs_nonneg _) (hM t ht).1,fun k => ?_⟩⟩
  change ‖c t • U t k‖ ≤ _
  rw [norm_smul,mul_assoc]
  exact mul_le_mul ((hK t (abs_le.mp ht)).trans (le_abs_self K)) ((hM t ht).2 k)
    (norm_nonneg _) (abs_nonneg _)

theorem Compose.window_difference (a : windowOrders s R) (b : windowOrders s T) :
    windowOrders s (fun t j => R t j - T t j) := by
  have alg {E : Type} [AddCommGroup E] [Module ℂ E] (x y : E) :
      x + (-1:ℂ) • y = x - y := by rw [neg_one_smul,sub_eq_add_neg]
  have h : (fun t j => R t j - T t j) = (fun t j => R t j + (-1:ℂ) • T t j) :=
    funext fun t => funext fun j => (alg (R t j) (T t j)).symm
  rw [h]
  exact window_sum a (window_scalar b _ continuous_const)

theorem Compose.window_measurable (lim : ∀ t, integerLimit s (R t) (Y t))
    (cont : ∀ e : ℝ, 0 < e → ∀ j, Continuous (fun t => cutAt s e (R t j))) (k : ℕ) :
    StronglyMeasurable (fun t => Y t k) := by
  let f (j : ℕ) (t : ℝ) := cutAt s ((k:ℝ)+1) (R t j)
  exact stronglyMeasurable_of_tendsto (f:=f) atTop
    (fun j => (cont _ (by positivity) j).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun t => lim t k)

#print axioms XuGap.Compose.window_sum
#print axioms XuGap.Compose.window_scalar
#print axioms XuGap.Compose.window_difference
#print axioms XuGap.Compose.window_measurable
end XuGap
