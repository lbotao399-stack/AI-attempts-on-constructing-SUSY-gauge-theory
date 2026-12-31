import ChargeLimit.TubeOpen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Extracting point values at strictly ordered Euclidean arguments.
The shrinking test never has to sample a time coincidence. -/
noncomputable section
open Paper Filter MeasureTheory Complex Metric
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
variable {k : ℕ}

def chamber (k : ℕ) : Set (Points k) := {x | ∀ i j, i < j → x j 3 < x i 3}

lemma chamber_open (k : ℕ) : IsOpen (chamber k) := by
  simp only [chamber,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

lemma euclidean_cont : Continuous (euclidean (k:=k)) := by
  unfold euclidean
  apply continuous_pi
  intro i
  apply continuous_pi
  intro μ
  split <;> fun_prop

lemma chamber_iff (x : Points k) : x ∈ chamber k ↔ euclidean x ∈ tube k := by
  constructor
  · intro h i j hij
    have hh := h i j hij
    constructor
    · simp [euclidean]
      linarith
    · have ht (μ : Fin 4) : (euclidean x i μ - euclidean x j μ).im =
          if μ = 3 then x j 3 - x i 3 else 0 := by
        by_cases hm : μ = 3
        · simp [euclidean,hm]; ring
        · simp [euclidean,hm]
      simp only [lorentzForm,ht]
      simpa [metric,Fin.sum_univ_four,pow_two] using sq_pos_of_ne_zero (sub_ne_zero.mpr hh.ne)
  · intro h i j hij
    have he := (h i j hij).1
    simp [euclidean] at he
    linarith

def window (x : Points k) (n : ℕ) : ContDiffBump x where
  rIn := node n / 2
  rOut := node n
  rIn_pos := half_pos (node_pos _)
  rIn_lt_rOut := half_lt_self (node_pos _)

def kernel (x : Points k) (n : ℕ) := (window x n).normed volume

def pointTest (x : Points k) (n : ℕ) : 𝓢(Points k,ℂ) :=
  (((window x n).hasCompactSupport_normed (μ:=volume)).comp_left
    (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((window x n).contDiff_normed (μ:=volume)))

@[simp] lemma pointTest_apply (x : Points k) (n : ℕ) (y : Points k) :
    pointTest x n y = (kernel x n y : ℂ) := rfl

lemma window_tendsto (x : Points k) {s : Set (Points k)} (hs : s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, tsupport (kernel x n) ⊆ s := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have ht : Tendsto node atTop (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_re,zero_re] using
      (Complex.continuous_re.tendsto _).comp nodes_tend
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  rw [kernel,ContDiffBump.tsupport_normed_eq]
  exact (closedBall_subset_closedBall hn.le).trans h

lemma pointTest_ordered {x : Points k} (hx : x ∈ chamber k) :
    ∀ᶠ n in atTop, TimeOrdered (pointTest x n) := by
  filter_upwards [window_tendsto x ((chamber_open k).mem_nhds hx)] with n hn
  refine ⟨((window x n).hasCompactSupport_normed (μ:=volume)).comp_left (g:=Complex.ofReal) (by simp),?_⟩
  exact (closure_mono fun y h => by
    change (kernel x n y : ℂ) ≠ 0 at h
    exact show kernel x n y ≠ 0 by exact_mod_cast h).trans hn

end ChargeLimit.Ordered
