import Su2Spatial.Diagonal

/-! Read a cylinder on one finite set of actual positive links. Every
projection on a sufficiently large spatial box is injective even when
the original integer labels included many lifts of a time coordinate. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

def boundedBorel (c : BoxScalar) : Prop :=
  ∀ r, Measurable (c r) ∧ ∃ M : ℝ, ∀ U, ‖c r U‖ ≤ M

theorem cylinder_coordinates (r : ℕ → FixedRegulator)
    (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop) (b : ℕ) :
    ∃ I : Type, Finite I ∧ ∃ f : ∀ j, I → Link (r j).geometry.n,
      (∀ᶠ j in atTop, Function.Injective (f j)) ∧
      ∀ c : BoxScalar, cylinder b c → boundedBorel c →
        ∃ a : (I → SU2) → ℂ, Measurable a ∧ (∃ M : ℝ, ∀ W, ‖a W‖ ≤ M) ∧
          ∀ᶠ j in atTop, ∀ U, c (r j) U = a (U ∘ f j) := by
  classical
  have hlarge : ∀ᶠ j in atTop, 2*b < (r j).geometry.n.space :=
    hs.eventually (eventually_gt_atTop _)
  obtain ⟨j₀,h₀⟩ := hlarge.exists
  let s := r j₀
  let A := {l : Link s.geometry.n | ∃ x, inCube b x ∧ projectSite s.geometry.n x = l.1}
  have h : ∀ l : A, ∃ x, inCube b x ∧ projectSite s.geometry.n x = l.val.1 := fun l => l.2
  choose x hx he using h
  let f := fun (j : ℕ) (l : A) => (projectSite (r j).geometry.n (x l),l.val.2)
  refine ⟨A,inferInstance,f,?_,?_⟩
  · filter_upwards [hlarge] with j hj
    intro l m hlm
    have h₁ := congrArg Prod.fst hlm
    have h₂ := congrArg Prod.snd hlm
    apply Subtype.ext
    refine Prod.ext ?_ h₂
    rw [← he,← he]
    exact project_change hj (ht j j₀) (hx l) (hx m) h₁
  intro c hc hb
  let g := fun (W : A → SU2) (l : Link s.geometry.n) => if h : l ∈ A then W ⟨l,h⟩ else 1
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro l
    by_cases hl : l ∈ A
    · simp only [g,dif_pos hl]
      exact measurable_pi_apply _
    · simp only [g,dif_neg hl]
      exact measurable_const
  obtain ⟨hm,M,hM⟩ := hb s
  refine ⟨c s ∘ g,hm.comp hg,⟨M,fun _ => hM _⟩,?_⟩
  filter_upwards [hlarge] with j hj
  intro U
  refine hc (r j) s hj h₀ U (g (U ∘ f j)) ⟨ht j j₀,?_⟩
  intro y hy i
  have hy' : (projectSite s.geometry.n y,i) ∈ A := ⟨y,hy,rfl⟩
  let l : A := ⟨(projectSite s.geometry.n y,i),hy'⟩
  have eq : projectSite (r j).geometry.n (x l) = projectSite (r j).geometry.n y :=
    project_change h₀ (ht j₀ j) (hx l) hy (he l)
  dsimp only [g]
  rw [dif_pos hy']
  exact congrArg U (Prod.ext eq.symm rfl)

end Thermal.Su2Construction
end
