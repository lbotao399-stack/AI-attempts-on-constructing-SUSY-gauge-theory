import ChVPoints
import VaEnd

/-!
# Separate coincident Euclidean times by infinitesimal time translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

variable {n : ℕ}

def perturb (x : Fin n → E4) (t : ℝ) (i : Fin n) : E4 :=
  x i + ((i.val : ℝ) * t) • EuclideanSpace.single 0 (1 : ℝ)

theorem time_perturb (x : Fin n → E4) (t : ℝ) (i : Fin n) :
    perturb x t i 0 = x i 0 + (i.val : ℝ) * t := by simp [perturb]

theorem distinct (x : Fin n → E4) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun i => perturb x t i 0) := by
  unfold Function.Injective
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  simp only [time_perturb]
  by_cases e : x i 0 = x j 0
  · filter_upwards [self_mem_nhdsWithin] with t ht u
    rw [e,add_right_inj] at u
    have h := mul_right_cancel₀ (ne_of_gt (show 0 < t from ht)) u
    exact Fin.ext (by exact_mod_cast h)
  · have m : Continuous (fun t : ℝ => x i 0 + (i.val : ℝ) * t - (x j 0 + (j.val : ℝ) * t)) :=
      by fun_prop
    have a := m.continuousAt (x := 0)
    have k := a.eventually_ne (show x i 0 + (i.val : ℝ) * 0 - (x j 0 + (j.val : ℝ) * 0) ≠ 0
      by simpa using sub_ne_zero.mpr e)
    filter_upwards [k.filter_mono nhdsWithin_le_nhds] with t h u
    exact (h (sub_eq_zero.mpr u)).elim

theorem injective_of_time {x : Fin n → E4} (h : Function.Injective (fun i => x i 0)) :
    Function.Injective x := fun _ _ e => h (congrFun e 0)

theorem extend_points {F : (Fin n → E4) → ℂ} {c : ℂ}
    (h : ContinuousOn F {x | Function.Injective x})
    (k : ∀ x : Fin n → E4, Function.Injective (fun i => x i 0) → F x = c)
    (x : Fin n → E4) (p : Function.Injective x) : F x = c := by
  have m : Continuous (perturb x) := by
    apply continuous_pi
    intro i
    unfold perturb
    fun_prop
  have d : Tendsto (perturb x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have u : perturb x 0 = x := by ext i j; simp [perturb]
    simpa only [u] using (m.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Set.Ioi 0)
  have e : Tendsto (perturb x) (𝓝[>] (0 : ℝ)) (𝓝[{y | Function.Injective y}] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨d,(distinct x).mono (fun _ a => injective_of_time a)⟩
  have r := (h x p).tendsto.comp e
  exact tendsto_nhds_unique r (tendsto_const_nhds.congr'
    ((distinct x).mono fun _ a => (k _ a).symm))

#print axioms ChiralValues.perturb
#print axioms ChiralValues.time_perturb
#print axioms ChiralValues.distinct
#print axioms ChiralValues.injective_of_time
#print axioms ChiralValues.extend_points
end ChiralValues
