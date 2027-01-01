import Su2Spatial.FullSites

/-! A single finite link space at each radius suffices for all large rectangles. The extension by the identity link is only used to identify the coefficient. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

def rectangle (t j : ℕ) : Shape :=
  ⟨2*(j+1),2*(t+1),⟨by omega⟩,⟨by omega⟩⟩

def enlarge (s : FixedRegulator) (t j : ℕ) : FixedRegulator where
  geometry := ⟨rectangle t j,by dsimp [rectangle]; omega,even_two_mul _,
    by dsimp [rectangle]; omega,even_two_mul _⟩
  spacing := s.spacing
  spacing_pos := s.spacing_pos
  beta := s.beta
  beta_nonneg := s.beta_nonneg

abbrev CellLink (b : ℕ) := {l : CoverSite × Fin 4 // inCell b l.1}

def cellMap (b : ℕ) (n : Shape) (l : CellLink b) : Link n :=
  (projectSite n l.val.1,l.val.2)

theorem cellMap.injective {n : Shape} (h : surrounds b n) : Function.Injective (cellMap b n) := by
  intro i j he
  exact Subtype.ext (Prod.ext (h.injective i.2 j.2 (congrArg Prod.fst he)) (congrArg (fun z : Link n => z.2) he))

theorem rectangle_surrounds (b : ℕ) : surrounds b (rectangle b b) := by
  simp [surrounds,rectangle]

instance (b : ℕ) : Fintype (CellLink b) :=
  Fintype.ofInjective _ (cellMap.injective (rectangle_surrounds b))

def cellScalar (f : (CellLink b → SU2) → ℂ) : BoxScalar :=
  fun r U => f (U ∘ cellMap b r.geometry.n)

theorem cellScalar.locality (f : (CellLink b → SU2) → ℂ) : cellCylinder b (cellScalar f) := by
  constructor
  · intro r s _ _ U V h
    exact congrArg f (funext fun i => h.2 _ i.2.cube _)
  intro r s _ _ U V h
  exact congrArg f (funext fun i => h _ i.2 _)

theorem cellScalar.borel {f : (CellLink b → SU2) → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : boundedBorel (cellScalar f) :=
  fun r => ⟨hf.comp (measurable_pi_lambda _ fun i =>
    measurable_pi_apply (cellMap b r.geometry.n i)), M, fun _ => hM _⟩

theorem cell_coordinates (hc : cellCylinder b c) (hb : boundedBorel c) :
    ∃ f : (CellLink b → SU2) → ℂ, Measurable f ∧ (∃ M : ℝ, ∀ W, ‖f W‖ ≤ M) ∧
      ∀ r : FixedRegulator, surrounds b r.geometry.n → c r = cellScalar f r := by
  classical
  let s : FixedRegulator := ⟨⟨rectangle b b,by dsimp [rectangle]; omega,even_two_mul _,
    by dsimp [rectangle]; omega,even_two_mul _⟩,1,one_pos,0,le_rfl⟩
  have hs : surrounds b s.geometry.n := rectangle_surrounds b
  let f := cellMap b s.geometry.n
  let g := fun W : CellLink b → SU2 => Function.extend f W (fun _ => 1)
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro l
    by_cases hl : ∃ i, f i = l
    · obtain ⟨i,rfl⟩ := hl
      have hinj : Function.Injective f := cellMap.injective hs
      simp only [g,hinj.extend_apply]
      exact measurable_pi_apply _
    · simp only [g,Function.extend,dif_neg hl]
      exact measurable_const
  obtain ⟨hm,M,hM⟩ := hb s
  refine ⟨c s ∘ g,hm.comp hg,⟨M,fun _ => hM _⟩,?_⟩
  intro r hr
  funext U
  apply hc.2 r s hr hs
  intro x hx i
  let l : CellLink b := ⟨(x,i),hx⟩
  exact ((cellMap.injective hs).extend_apply (U ∘ cellMap b r.geometry.n) (fun _ => 1) l).symm

end Thermal.Su2Construction
end
