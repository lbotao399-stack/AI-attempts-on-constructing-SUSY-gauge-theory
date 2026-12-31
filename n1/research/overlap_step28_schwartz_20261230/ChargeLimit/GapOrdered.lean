import ChargeLimit.GapPositions
import Mathlib.Data.Fin.Tuple.Sort

/-! Strictly ordered times suffice even for products at
coincident times, as long as the four-dimensional points differ. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps
variable {n k : ℕ} {χ : Fin 3} {X Y : Tuple4 n} {u : Points n} {j : Slot n}

abbrev Readings := ∀ n, Set (Tuple4 n → ℂ)
variable {R : Readings} {f : Tuple4 n → ℂ}

def OrderedTimes (X : Tuple4 n) := StrictMono (fun i => X i 3)

def Separate (R : Readings) := ∀ n, ∀ f ∈ R n, ContinuousOn f {X | Function.Injective X}

def Permutes (R : Readings) := ∀ n, ∀ f ∈ R n, ∀ σ : Equiv.Perm (Fin n),
  ∃ g ∈ R n, ∃ s : ℂ, s*s = 1 ∧ ∀ X, Function.Injective X → f X = s * g (X ∘ σ)

def DistinctZero (R : Readings) := ∀ n, ∀ f ∈ R n, ∀ X, Function.Injective X → f X = 0

lemma OrderedTimes.injective (h : OrderedTimes X) : Function.Injective X :=
  fun _ _ e => StrictMono.injective h (congrArg (fun z : Space => z 3) e)

lemma OrderedTimes.place (h : OrderedTimes X) (χ : Fin 3) (u : Points n) :
    OrderedTimes (Gaps.place χ X u) := by
  simpa only [OrderedTimes,place_time] using h

def separateTime (X : Tuple4 n) (r : ℝ) (i : Fin n) :=
  X i + (r*i.val) • (EuclideanSpace.single (3 : Fin 4) (1:ℝ))

lemma perturb (h : Monotone (fun i => X i 3)) {r : ℝ} (hr : 0 < r) :
    OrderedTimes (separateTime X r) := by
  intro i j hij
  have ho := mul_lt_mul_of_pos_left (show (i.val:ℝ) < j.val by exact_mod_cast hij) hr
  simpa [separateTime] using add_lt_add_of_le_of_lt (h hij.le) ho

lemma perturb_limit (h : Monotone (fun i => X i 3)) :
    Tendsto (separateTime X) (𝓝[>] 0) (𝓝[{Y | Function.Injective Y}] X) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (separateTime X) := by unfold separateTime; fun_prop
    simpa [show separateTime X 0 = X by ext1 i; simp [separateTime]]
      using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  · exact eventually_mem_nhdsWithin.mono (fun _ hr => (perturb h hr).injective)

theorem distinct (c : Separate R) (p : Permutes R)
    (h : ∀ n, ∀ f ∈ R n, ∀ X, OrderedTimes X → f X = 0) : DistinctZero R := by
  intro n f hf X hX
  let σ := Tuple.sort (fun i => X i 3)
  have ho : Monotone (fun i => (X ∘ σ) i 3) := Tuple.monotone_sort (fun i => X i 3)
  obtain ⟨g,hg,s,_,he⟩ := p n f hf σ
  have ht := (c n g hg _ (hX.comp σ.injective)).tendsto.comp (perturb_limit ho)
  have hz : g (X ∘ σ) = 0 := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
      (fun _ hr => (h n g hg _ (perturb ho hr)).symm)))
  rw [he X hX,hz,mul_zero]

end ChargeLimit.Heat.Gaps
