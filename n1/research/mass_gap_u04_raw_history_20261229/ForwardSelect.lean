import XuGap.ForwardRows
import XuGap.ActualU1SourceWellDefinedU01

/-!
# A measurable finite choice of paths, with the original AP seam

The input is the whole recorded array. No distribution of branches
or independence between occurrences is assumed.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

variable {n : ℕ} {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I]

theorem choose_limited {f : Ω → I → ℂ} {σ : Ω → I} (hs : Measurable σ)
    (h : ∀ i, Limited fun w => f w i) : Limited (fun w => f w (σ w)) := by
  classical
  have hf : Measurable (fun p : Ω × I => f p.1 p.2) :=
    measurable_from_prod_countable fun i => (h i).1
  choose M hm using fun i => (h i).2
  refine ⟨hf.comp (measurable_id.prodMk hs),∑ i, |M i|,fun w => ?_⟩
  exact ((hm (σ w) w).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (M i)) (Finset.mem_univ (σ w)))

theorem choose_line {x : Ω → I → Line n} {σ : Ω → I} (hs : Measurable σ)
    (h : ∀ i, RegularLine fun w => x w i) : RegularLine (fun w => x w (σ w)) :=
  ⟨fun j => choose_limited (f := fun w i => (x w i).row j) hs fun i => (h i).1 j,
    choose_limited (f := fun w i => (x w i).sign) hs fun i => (h i).2⟩

abbrev Route (k : ℕ) := List (Link k × Bool)

variable {k : ℕ}

def crossing (e : Link k) : ℝ :=
  if (coord e.1 e.2).val + 1 = k then -1 else 1

theorem crossing_original (e : Link k) : (crossing e : ℂ) = spinSeam e.1 e.2 := by
  unfold crossing spinSeam
  split <;> simp

def seam (p : Route k) : ℝ := (p.map fun d => crossing d.1).prod

def holonomy (p : Route k) (U : Config k) : SU2 :=
  (p.map fun d => if d.2 then (U d.1)⁻¹ else U d.1).prod

theorem holonomy_continuous (p : Route k) : Continuous (holonomy p) := by
  induction p with
  | nil => exact continuous_const
  | cons e p ih =>
    change Continuous (fun U : Config k =>
      (if e.2 then (U e.1)⁻¹ else U e.1) * holonomy p U)
    by_cases he : e.2 = true
    · simp only [he,if_true]
      exact (continuous_apply _).inv.mul ih
    · simp only [he,if_false]
      exact (continuous_apply _).mul ih

def signedColour (p : Route k) (a b : Fin 3) (U : Config k) : ℝ :=
  seam p * adjColor (holonomy p U) a b

theorem path_limited {U : Ω → Config k} (hu : Measurable U) (p : Route k) (a b : Fin 3) :
    Limited (fun w => (signedColour p a b (U w) : ℂ)) := by
  apply limited_pull (F := fun V => (signedColour p a b V : ℂ)) hu
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    ((XuGap.ActualU1SourceWellDefinedU01.adjColor_continuous a b).comp (holonomy_continuous p)))

theorem branch_limited {U : Ω → Config k} (hu : Measurable U) {σ : Ω → I} (hs : Measurable σ)
    (p : I → Route k) (a b : Fin 3) :
    Limited (fun w => (signedColour (p (σ w)) a b (U w) : ℂ)) :=
  choose_limited (f := fun w i => (signedColour (p i) a b (U w) : ℂ)) hs
    fun i => path_limited hu (p i) a b

#print axioms XuGap.Forward.choose_limited
#print axioms XuGap.Forward.choose_line
#print axioms XuGap.Forward.Route
#print axioms XuGap.Forward.crossing
#print axioms XuGap.Forward.crossing_original
#print axioms XuGap.Forward.seam
#print axioms XuGap.Forward.holonomy
#print axioms XuGap.Forward.holonomy_continuous
#print axioms XuGap.Forward.signedColour
#print axioms XuGap.Forward.path_limited
#print axioms XuGap.Forward.branch_limited

end XuGap.Forward
