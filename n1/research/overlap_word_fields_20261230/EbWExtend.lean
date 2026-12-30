import EbWColumns
import EbWUnique

/-! Assemble linearity in the label and test. Passage to the graph limit
preserves the original two exponents, constant and finite test seminorm. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {K : Kernel T I}

theorem assemble (h : Core T (Submodule.span ℂ (Set.range E))) (p : FiniteBound E K) :
    ∃ B : MatrixForm T, ∀ V f, Tracks E (K V f) (fun v w => B V f v w) := by
  choose b hb using columns h p
  choose x hx using near_exists h
  refine ⟨LinearMap.mk₂ ℂ b ?_ ?_ ?_ ?_,hb⟩
  · intro U V f
    refine LinearMap.ext₂ fun v w => ?_
    have a := hb (U+V) f (hx v) (hx w)
    simp only [map_add,LinearMap.add_apply,kernel_add] at a
    exact tendsto_nhds_unique a ((hb U f (hx v) (hx w)).add (hb V f (hx v) (hx w)))
  · intro c V f
    refine LinearMap.ext₂ fun v w => ?_
    have a := hb (c • V) f (hx v) (hx w)
    simp only [map_smul,LinearMap.smul_apply,kernel_smul] at a
    exact tendsto_nhds_unique a ((hb V f (hx v) (hx w)).const_mul c)
  · intro V f g
    refine LinearMap.ext₂ fun v w => ?_
    have a := hb V (f+g) (hx v) (hx w)
    simp only [map_add,kernel_add] at a
    exact tendsto_nhds_unique a ((hb V f (hx v) (hx w)).add (hb V g (hx v) (hx w)))
  · intro c V f
    refine LinearMap.ext₂ fun v w => ?_
    have a := hb V (c • f) (hx v) (hx w)
    simp only [map_smul,kernel_smul] at a
    exact tendsto_nhds_unique a ((hb V f (hx v) (hx w)).const_mul c)

theorem extend : ExtendClaim := by
  intro T I E K h p
  obtain ⟨B,u⟩ := assemble h p
  have b : Matches E K B := fun V f x y => tendsto_nhds_unique
    (u V f (constant E x) (constant E y)) tendsto_const_nhds
  have a (V : T.L) : ∃ N m, Bilateral T B V N m := by
    obtain ⟨N,m,C,s,c,d⟩ := p V
    refine ⟨N,m,C,s,c,fun f v w => ?_⟩
    obtain ⟨x,hx⟩ := near_exists h v
    obtain ⟨y,hy⟩ := near_exists h w
    have t := ((hx N).norm.const_mul (C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f)).mul
      (hy m).norm
    exact le_of_tendsto_of_tendsto' (u V f hx hy).norm t (fun n => d f (x n) (y n))
  exact ⟨B,⟨b,a⟩,fun _ z => unique h z.1 b z.2 a⟩

#print axioms WordEstimate.assemble
#print axioms WordEstimate.extend
end WordEstimate
