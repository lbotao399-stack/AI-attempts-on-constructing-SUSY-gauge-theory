import MassLift.Regions
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Open separation on the cover with a finite set of nearby translates. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function XuGap.CommonOS

def ordinaryRelation : Set (Point × Point) := {p | p.1 ≠ p.2}

theorem ordinary_open : IsOpen ordinaryRelation :=
  isOpen_ne_fun continuous_fst continuous_snd

def window (d : ℝ) : Set Point := {x | ∀ μ, |x μ| < d}

theorem coord_cont (μ : Fin 4) : Continuous (fun x : Point => x μ) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) μ).continuous

theorem window_open (d : ℝ) : IsOpen (window d) := by
  have e : window d = ⋂ μ, {x : Point | |x μ| < d} := by ext; simp [window]
  rw [e]
  exact isOpen_iInter_of_finite fun μ => isOpen_lt
    (continuous_abs.comp (coord_cont μ)) continuous_const

abbrev Neighbor := Fin 4 → Set.Icc (-1 : ℤ) 1

def torusRelation (d : ℝ) : Set (Point × Point) :=
  {p | ∀ m : Neighbor, ∃ μ, p.1 μ ≠ p.2 μ + d * (m μ).val}

theorem torus_open (d : ℝ) : IsOpen (torusRelation d) := by
  have e : torusRelation d = ⋂ m : Neighbor, ⋃ μ,
      {p : Point × Point | p.1 μ ≠ p.2 μ + d * (m μ).val} := by
    ext
    simp [torusRelation]
  rw [e]
  refine isOpen_iInter_of_finite fun m => isOpen_iUnion fun μ => isOpen_ne_fun ?_ ?_
  · exact (coord_cont μ).comp continuous_fst
  · exact ((coord_cont μ).comp continuous_snd).add continuous_const

theorem finite_shifts {x y : Point} {d : ℝ} (hd : 0 < d)
    (hx : x ∈ window d) (hy : y ∈ window d) :
    (x,y) ∈ torusRelation d ↔ ∀ m : Fin 4 → ℤ, ∃ μ, x μ ≠ y μ + d * m μ := by
  refine ⟨?_, fun h m => h (fun μ => (m μ).val)⟩
  intro h m
  by_contra! he
  have hb (μ : Fin 4) : m μ ∈ Set.Icc (-1 : ℤ) 1 := by
    have ex := abs_lt.mp (hx μ)
    have ey := abs_lt.mp (hy μ)
    constructor
    · by_contra hn
      have hm : (m μ : ℝ) ≤ -2 := by exact_mod_cast (by omega : m μ ≤ -2)
      linarith [he μ, mul_le_mul_of_nonneg_left hm hd.le]
    · by_contra hn
      have hm : (2 : ℝ) ≤ (m μ : ℝ) := by exact_mod_cast (by omega : 2 ≤ m μ)
      linarith [he μ, mul_le_mul_of_nonneg_left hm hd.le]
  obtain ⟨μ,hμ⟩ := h (fun μ => ⟨m μ,hb μ⟩)
  exact hμ (he μ)

#print axioms MassLift.ordinaryRelation
#print axioms MassLift.ordinary_open
#print axioms MassLift.window
#print axioms MassLift.coord_cont
#print axioms MassLift.window_open
#print axioms MassLift.Neighbor
#print axioms MassLift.torusRelation
#print axioms MassLift.torus_open
#print axioms MassLift.finite_shifts

end MassLift
end
