import WeylTail.Dyadic

/-! The normalized dyadic sum is finite. Its supremum lies between the truncated inverse moment and twice that moment. -/
namespace XuGap.WeylTail
noncomputable section
open scoped BigOperators

section
open MeasureTheory Filter Topology ActualFiniteSU2OverlapU01
open WeylMaximum (least)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 < t)
local notation "law" => linkMeasure n
local notation "s" => Real.sqrt (WeylMaximum.least U)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "G" => ModeProduct.density β U 0
local notation "M" => WeylMaximum.density β U (fun _ => t)
local notation "H" => fun (y : ℝ) => ∫ A : Config n, small β A y ∂linkMeasure n
local notation "R" => fun (y : ℝ) => ∫ A : Config n, inverse β A y ∂linkMeasure n

def probability :=
  (∫ A in {A : Config n | Real.sqrt (least A) ≤ t}, ModeProduct.density β A 0 ∂law) / Z

def cost (m : ℕ) := a * ((probability (n:=n) β t / t) +
  ∑ i ∈ Finset.range m, probability (n:=n) β (t/2^i) / (t/2^i))

def budget := ⨆ m : ℕ, cost (n:=n) β a t m

theorem rewrite (m : ℕ) :
    cost (n:=n) β a t m = a * (H t + ∑ i ∈ Finset.range m, H (t/2^i)) / Z := by
  simp only [cost,probability,supported,mul_div_assoc,add_div,Finset.sum_div]
  refine congrArg _ (congrArg₂ (·+·) ?_ (Finset.sum_congr rfl fun _ _ => ?_)) <;> ring

include lo even ha ht

theorem upper (m : ℕ) : cost (n:=n) β a t m ≤ 2 * moment (n:=n) β a t := by
  rw [rewrite,moment]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (integrated β lo even t ht m).2 ha.le) (BareBound.zero_mass β lo even).le) ?_
  apply le_of_eq
  ring

theorem ceiling : budget (n:=n) β a t ≤ 2 * moment (n:=n) β a t :=
  ciSup_le (upper β lo even a ha t ht)

theorem lower : moment (n:=n) β a t ≤ budget (n:=n) β a t := by
  have h : BddAbove (Set.range (cost (n:=n) β a t)) :=
    ⟨_,by rintro _ ⟨m,rfl⟩; exact upper β lo even a ha t ht m⟩
  have v := ((tendsto_const_nhds (x:=R t)).sub (endpoint β lo even t ht)).const_mul a
  rw [sub_zero] at v
  refine le_of_tendsto (v.div_const Z) (Eventually.of_forall fun m => ?_)
  refine le_trans ?_ (le_ciSup h m)
  rw [rewrite]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (integrated β lo even t ht m).1 ha.le)
    (BareBound.zero_mass β lo even).le

theorem margin (m : ℕ) : cost (n:=n) β a t m ≤ budget (n:=n) β a t := by
  exact le_ciSup ⟨_,by rintro _ ⟨j,rfl⟩;exact upper β lo even a ha t ht j⟩ m

end

/-! The criterion uses cumulative probabilities on the original massless sea. Uniformity in the length of the dyadic sum retains every unresolved scale. -/
section
open ActualFiniteSU2OverlapU01 MeasureTheory Filter Topology
variable (q : ActualU1FiniteStages) (t : ℕ → ℝ)
    (a : Tendsto (fun i => (q i).spacing) atTop (𝓝 0))
local notation "T" => fun i => fun (_ : Fin 2) => t i
local notation "P" => fun i => WeylMaximum.project (n:=Geometry.n (FixedRegulator.geometry (q i))) (T i)
local notation "A" => fun (i : ℕ) => FixedRegulator.spacing (q i)
local notation "B" => fun (i : ℕ) => FixedRegulator.beta (q i)
local notation "N" => fun (i : ℕ) => Geometry.n (FixedRegulator.geometry (q i))
local notation "V" => fun (i : ℕ) => optimum (n:=N i) (B i) (A i) (t i)
local notation "M" => fun (i : ℕ) => moment (n:=N i) (B i) (A i) (t i)

local notation "C" => fun (i m : ℕ) => cost (n:=N i) (B i) (A i) (t i) m
local notation "D" => fun (i : ℕ) => budget (n:=N i) (B i) (A i) (t i)
variable (p : ∀ i, 0 < t i)

theorem moment_nonnegative (i : ℕ) : 0 ≤ M i :=
  (positive (q i).beta (q i).geometry.lower (q i).geometry.even (q i).spacing
    (q i).spacing_pos (t i)).trans (difference (q i).beta (q i).geometry.lower
      (q i).geometry.even (q i).spacing (q i).spacing_pos (t i)).1

include p

theorem compare_budget (i : ℕ) : M i ≤ D i ∧ D i ≤ 2 * M i :=
  ⟨lower (q i).beta (q i).geometry.lower (q i).geometry.even (q i).spacing
    (q i).spacing_pos (t i) (p i),ceiling (q i).beta (q i).geometry.lower
    (q i).geometry.even (q i).spacing (q i).spacing_pos (t i) (p i)⟩

theorem equivalent_budget : Tendsto M atTop (𝓝 0) ↔ Tendsto D atTop (𝓝 0) := by
  have h := compare_budget q t p
  constructor
  · intro y
    have u := y.const_mul 2
    rw [mul_zero] at u
    exact squeeze_zero (fun i => (moment_nonnegative q t i).trans (h i).1)
      (fun i => (h i).2) u
  intro y
  exact squeeze_zero (moment_nonnegative q t) (fun i => (h i).1) y

theorem uniform :
    Tendsto D atTop (𝓝 0) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ m, C i m ≤ ε := by
  constructor
  · intro h ε e
    filter_upwards [h.eventually (gt_mem_nhds e)] with i hi m
    exact (margin (q i).beta (q i).geometry.lower (q i).geometry.even (q i).spacing
      (q i).spacing_pos (t i) (p i) m).trans hi.le
  intro h
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun i =>
      hc.trans_le ((moment_nonnegative q t i).trans (compare_budget q t p i).1)
  intro c hc
  filter_upwards [h _ (half_pos hc)] with i hi
  exact (ciSup_le hi).trans_lt (half_lt_self hc)

include a

theorem probability_test :
    signed q t ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ m, C i m ≤ ε :=
  (criterion q t a).trans ((equivalent_budget q t p).trans (uniform q t p))

theorem absolute_test :
    resolved q t ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ m, C i m ≤ ε :=
  (equivalent q t).symm.trans (probability_test q t a p)

end

end
end XuGap.WeylTail
#print axioms XuGap.WeylTail.probability
#print axioms XuGap.WeylTail.cost
#print axioms XuGap.WeylTail.budget
#print axioms XuGap.WeylTail.rewrite
#print axioms XuGap.WeylTail.upper
#print axioms XuGap.WeylTail.ceiling
#print axioms XuGap.WeylTail.lower
#print axioms XuGap.WeylTail.margin
#print axioms XuGap.WeylTail.moment_nonnegative
#print axioms XuGap.WeylTail.compare_budget
#print axioms XuGap.WeylTail.equivalent_budget
#print axioms XuGap.WeylTail.uniform
#print axioms XuGap.WeylTail.probability_test
#print axioms XuGap.WeylTail.absolute_test
