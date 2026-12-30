import GaugeBase
import Jets

/-! Uniform **finite degree at fixed cutoff** and coefficientwise integration.
No uniform estimates over cutoffs or interchange of infinite limits. -/
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace Gauge1655
variable {Ω : Type} (G : IntGood Ω)

theorem goodSum {ι : Type} (s : Finset ι) (f : ι → Ω → ℂ)
    (h : ∀ i ∈ s, G.good (f i)) : G.good (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact G.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact G.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem intZero : G.integrate (fun _ => 0) = 0 := by
  simpa using G.scale 0 (G.const 0)

theorem intSum {ι : Type} (s : Finset ι) (f : ι → Ω → ℂ)
    (h : ∀ i ∈ s, G.good (f i)) :
    G.integrate (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, G.integrate (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact intZero G
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, G.good (f j) := fun j hj => h j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [G.additive (h i (mem_insert_self _ _)) (goodSum G s f hs), ih hs]

/-- A global degree bound is required. Gauge-wise polynomiality alone
does not entail polynomiality of the integral. -/
structure FinCoeffs (p : Ω → ℂ[X]) : Prop where
  degree : ∃ n : ℕ, ∀ x, (p x).natDegree ≤ n
  regular : ∀ k : ℕ, G.good (fun x => (p x).coeff k)

def Series (f : Ω → ℂ → ℂ) : Prop :=
  ∃ p : Ω → ℂ[X], (∀ x m, f x m = (p x).eval m) ∧ FinCoeffs G p

theorem seriesFixed {f : Ω → ℂ} (h : G.good f) : Series G (fun x _ => f x) := by
  refine ⟨fun x => C (f x), fun x m => by simp, ⟨0, fun x => by simp⟩, ?_⟩
  intro k
  by_cases hk : k = 0
  · simpa [hk] using h
  · simp only [coeff_C, if_neg hk]
    exact G.const 0

theorem seriesConst (z : ℂ) : Series G (fun _ _ => z) := seriesFixed G (G.const z)

theorem seriesMass : Series G (fun _ m => m) :=
  ⟨fun _ => X, fun _ m => by simp, ⟨1, fun _ => by simp⟩, fun k => G.const (X.coeff k)⟩

variable {G} {f g : Ω → ℂ → ℂ}

theorem seriesAdd (h : Series G f) (i : Series G g) :
    Series G (fun x m => f x m + g x m) := by
  obtain ⟨p, ep, ⟨n, hn⟩, hp⟩ := h
  obtain ⟨q, eq, ⟨l, hl⟩, hq⟩ := i
  refine ⟨fun x => p x + q x, fun x m => by simp only [ep,eq,eval_add], ⟨max n l, ?_⟩, ?_⟩
  · exact fun x => (natDegree_add_le ..).trans (max_le_max (hn x) (hl x))
  · intro k
    simp only [coeff_add]
    exact G.add (hp k) (hq k)

theorem seriesMul (h : Series G f) (i : Series G g) :
    Series G (fun x m => f x m * g x m) := by
  obtain ⟨p, ep, ⟨n, hn⟩, hp⟩ := h
  obtain ⟨q, eq, ⟨l, hl⟩, hq⟩ := i
  refine ⟨fun x => p x * q x, fun x m => by simp only [ep,eq,eval_mul], ⟨n+l, ?_⟩, ?_⟩
  · exact fun x => natDegree_mul_le.trans (Nat.add_le_add (hn x) (hl x))
  · intro k
    simp only [coeff_mul]
    exact goodSum G _ _ fun ij _ => G.mul (hp ij.1) (hq ij.2)

theorem seriesNeg (h : Series G f) : Series G (fun x m => -f x m) := by
  simpa using seriesMul (seriesConst G (-1)) h

theorem seriesSub (h : Series G f) (i : Series G g) :
    Series G (fun x m => f x m - g x m) := by
  simpa only [sub_eq_add_neg] using seriesAdd h (seriesNeg i)

theorem seriesSum {ι : Type} (s : Finset ι) (a : ι → Ω → ℂ → ℂ)
    (h : ∀ i ∈ s, Series G (a i)) : Series G (fun x m => ∑ i ∈ s, a i x m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact seriesConst G 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact seriesAdd (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem seriesCoeffs (h : Series G f) (p : Ω → ℂ[X])
    (eq : ∀ x m, (p x).eval m = f x m) : FinCoeffs G p := by
  obtain ⟨q, hq, good⟩ := h
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  rw [show p = q from funext fun x => Polynomial.funext fun m => (eq x m).trans (hq x m)]
  exact good

/-- Both sides of the evaluation and coefficient identities are certified. -/
structure Integrated (G : IntGood Ω) (f : Ω → ℂ → ℂ) (p : Ω → ℂ[X]) (P : ℂ[X]) : Prop where
  localPoly : ∀ x m, (p x).eval m = f x m
  allOrders : FinCoeffs G p
  atMass : ∀ m, G.good (fun x => f x m)
  polynomial : ∀ m, P.eval m = G.integrate (fun x => f x m)
  coefficients : ∀ k, P.coeff k = G.integrate (fun x => (p x).coeff k)

theorem integrateSeries (h : Series G f) (p : Ω → ℂ[X])
    (eq : ∀ x m, (p x).eval m = f x m) :
    ∃ P, Integrated G f p P := by
  have hp := seriesCoeffs h p eq
  obtain ⟨n, hn⟩ := hp.degree
  let c := fun k x => (p x).coeff k
  let mon := fun k => C (G.integrate (c k)) * X ^ k
  let part := fun m k x => m ^ k * c k x
  have ok (m : ℂ) (k : ℕ) := G.mul (G.const (m ^ k)) (hp.regular k)
  have expand (m : ℂ) : (fun x => f x m) =
      (fun x => ∑ k ∈ range (n+1), part m k x) := by
    funext x
    rw [← eq, (p x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn x)),eval_finsetSum]
    exact sum_congr rfl fun k _ => by simp only [eval_mul,eval_C,eval_pow,eval_X]; exact mul_comm _ _
  refine ⟨∑ k ∈ range (n+1), mon k, eq, hp, ?_, ?_, ?_⟩
  · intro m
    rw [expand]
    exact goodSum G _ _ fun k _ => ok m k
  · intro m
    rw [expand, intSum G _ _ (fun k _ => ok m k), eval_finsetSum]
    refine sum_congr rfl fun k _ => ?_
    simp only [mon,eval_mul,eval_C,eval_pow,eval_X,c]
    rw [G.scale _ (hp.regular k),mul_comm]
  · intro k
    simp only [mon, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range,c]
    split
    · rfl
    · rename_i out
      have z (x : Ω) : (p x).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by
        have := hn x
        omega)
      simp only [z,intZero]

end Gauge1655
