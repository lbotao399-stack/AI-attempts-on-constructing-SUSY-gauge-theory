import XuGap.SeparatedSmear

/-!
# Complementary current shells for the two separated profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l : Filter α} {P : Separated I E} {M : MovingProbes P l}

/-- The odd descendant is ordered first. Moving the odd current
to the chiral spectator accounts for the minus sign in complement.
The same four-space quotient contains both variations. -/
structure ProductShell (M : MovingProbes P l) where
  v : E
  w : E
  left : E →ₗ[ℂ] ℂ
  right : E →ₗ[ℂ] ℂ
  first : SharedShell M v left
  second : SharedShell M w right
  outside : α → ℂ
  complement : ∀ᶠ r in l, first.p r - second.p r + outside r = 0
  conserved : ∀ᶠ r in l, outside r = 0

variable [l.NeBot] (A : ProductShell M)

theorem ProductShell.transfer : A.left A.v = A.right A.w := by
  apply tendsto_nhds_unique A.first.transfer
  apply A.second.transfer.congr'
  filter_upwards [A.complement,A.conserved] with r h e
  rw [e,add_zero,sub_eq_zero] at h
  exact h.symm

theorem ProductShell.derivative (chiral : A.w = 0) : A.left A.v = 0 := by
  rw [A.transfer,chiral,map_zero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {m : Filter ι} {k : ι → V × V → ℂ}

/-- The derivative of the mollified pair uses q acting on the odd
descendant in either slot. A finite sum allows independent test
directions, cutoff decompositions and changes of coordinates. -/
structure SeparatedMotion (M : MovingProbes P l) (m : Filter ι)
    (k : ι → V × V → ℂ) : Prop where
  motion : ∀ z ∈ offDiagonal V, ∃ U : Set (V × V), IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧
    ∀ᶠ i in m, ∀ x ∈ U, ∃ D : V × V →L[ℝ] ℂ, HasFDerivAt (k i) D x ∧
      ∀ d, ∃ (n : ℕ) (a : Fin n → ProductShell M),
        (∀ j, (a j).w = 0) ∧ D d = ∑ j, (a j).left (a j).v

theorem SeparatedMotion.flat (B : SeparatedMotion M m k) : FlatAway m k := by
  intro z hz
  obtain ⟨U,o,c,u,h⟩ := B.motion z hz
  refine ⟨U,o,c,u,?_⟩
  filter_upwards [h] with i r
  intro x hx
  obtain ⟨D,e,b⟩ := r x hx
  have hd : D = 0 := by
    apply ContinuousLinearMap.ext
    intro d
    obtain ⟨n,a,w,t⟩ := b d
    rw [t,Finset.sum_eq_zero (fun j _ => (a j).derivative (w j))]
    rfl
  rwa [← hd]


#print axioms XuGap.ProductShell.transfer
#print axioms XuGap.ProductShell.derivative
#print axioms XuGap.SeparatedMotion.flat

end XuGap
