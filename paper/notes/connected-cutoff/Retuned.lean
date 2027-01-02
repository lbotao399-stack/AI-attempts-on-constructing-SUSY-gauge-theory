import TargetCutoff
import Plateau
import Fields

/-! The physical smooth weight is unrestricted inside the collar.
In particular the flat function used to control integrability is absent
from the comparison formula. -/
namespace Paper.ConnectedCutoff
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {N : ℕ+} {β β' t : ℝ} {c : SU2 → ℝ}

/-- The bare sharp regulator, at the doubled fine plaquettes. -/
def hard (t : ℝ) (g : SU2) : ℝ := if size g ≤ t then 1 else 0

theorem hard_finite (ht : 0 < t) (hs : t ≤ 1/2000)
    {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    Integrable (reading β (hard t) O) (gaugeMeasure (N*2)) ∧
      latticeIntegral (N:=N) β (hard t) (fun _ => 1) ≠ 0 := by
  obtain ⟨p,hp,_,flat⟩ := plateau_exists (δ:=2*t) (by linarith) (by linarith)
  have h : ∀ g, size g ≤ t → p g = 1 := fun g hg => flat g (by linarith)
  have eq : reading β (hard t) O = (collar N t).indicator (reading β p O) := by
    funext U
    unfold reading hard
    rw [restrict_weight (β:=β) (N:=N) h U]
    by_cases hu : U ∈ collar N t
    · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,Complex.ofReal_zero,zero_mul]
  refine ⟨eq.symm ▸ (finite (β:=β) hp hO).indicator (collar_closed N t).measurableSet,?_⟩
  unfold hard
  rw [restrict_mark (N:=N) (β:=β) h (fun _ => 1)]
  exact vacuum_ne hp (collar_nhds N ht)

/-- Difference of the two marked densities after subtracting the same
multiple of the vacuum difference. The hard contribution vanishes off the
collar. On the collar both contributions must be retained. -/
def centered (β β' : ℝ) (c : SU2 → ℝ) (t : ℝ)
    (O O' : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : ℂ :=
  (reading β c O U - reading β' (hard t) O' U) -
    expectation β' (hard t) O' *
      (reading (N:=N) β c (fun _ => 1) U - reading (N:=N) β' (hard t) (fun _ => 1) U)

theorem compare_retuned (hc : IsCutoff c) (ht : 0 < t) (hs : t ≤ 1/2000)
    {O O' : GaugeField (N*2) → Grassmann N} (hO : Tame O) (hO' : Tame O') :
    expectation β c O - expectation β' (hard t) O' =
      (∫ U, centered β β' c t O O' U ∂gaugeMeasure (N*2)) /
        latticeIntegral (N:=N) β c (fun _ => 1) := by
  have a := finite (β:=β) hc hO
  have b := hard_finite (β:=β') ht hs hO'
  have d := finite (N:=N) (β:=β) hc (tame_const 1)
  have e := hard_finite (N:=N) (β:=β') ht hs (tame_const 1)
  have hv := vacuum_ne (N:=N) (β:=β) hc (s:=Set.univ) Filter.univ_mem
  rw [setIntegral_univ] at hv
  exact retuned a b.1 d e.1 hv e.2

/-- Ordered fields with the target normalization, allowing full mixing. -/
def column {k : ℕ} (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun j => ∑ a, Z (l j) a • latticeField (x j) U a).prod

theorem column_tame {k : ℕ} (x : Fin k → Lattice N) (l : Fin k → Field)
    (Z : Matrix Field Field ℂ) : Tame (column x l Z) := by
  intro L
  have h := Reflection.column_continuous x l Z L
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable,C,fun U => hC U (Set.mem_univ U)⟩

/-- No restriction on the test, no reordering, and no assumption of distinct
sites. The two arrays may have different couplings and field fits. -/
theorem compare_words (hc : IsCutoff c) (ht : 0 < t) (hs : t ≤ 1/2000)
    {k : ℕ} (a : ℝ) (Z Z' : Matrix Field Field ℂ)
    (l : Fin k → Field) (f : (Fin k → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f -
    latticeCorrelation (N:=N) a β' (hard t) Z' l f =
    ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
      ((∫ U, centered β β' c t (column x l Z) (column x l Z') U ∂gaugeMeasure (N*2)) /
       latticeIntegral (N:=N) β c (fun _ => 1)) := by
  unfold latticeCorrelation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub]
  exact congrArg (_ * ·) (compare_retuned (β:=β) (β':=β') hc ht hs
    (column_tame x l Z) (column_tame x l Z'))

end
end Paper.ConnectedCutoff
