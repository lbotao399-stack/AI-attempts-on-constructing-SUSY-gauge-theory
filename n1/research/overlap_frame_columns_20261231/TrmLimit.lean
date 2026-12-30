import TrmPair

/-!
# Passing two frame parameters to the limit independently
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A B : ℕ → GroupPair → Module.End ℂ W}
    {a b : GroupPair → Module.End ℂ W}

def Joint (A : ℕ → GroupPair → Module.End ℂ W) (a : GroupPair → Module.End ℂ W) : Prop :=
  ∀ g (x : ℕ → W) (y : W), Tendsto x atTop (𝓝 y) →
    Tendsto (fun i => A i g (x i)) atTop (𝓝 (a g y))

theorem const_joint [FiniteDimensional ℂ W] (a : GroupPair → Module.End ℂ W) :
    Joint (fun _ => a) a := by
  intro g x y t
  exact ((a g).continuous_of_finiteDimensional.tendsto y).comp t

theorem paired_limit (s : Finset GroupPair) (c : GroupPair → ℂ) (l : Joint A a) (r : Joint B b)
    {x : ℕ → W} {y : W} (t : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun i => paired s c (A i) (B i) (x i)) atTop (𝓝 (paired s c a b y)) := by
  simp only [paired_apply]
  exact tendsto_finset_sum _ fun g _ => (l g⁻¹ _ _ (r g x y t)).const_smul (c g)

theorem paired_limit_ident (s : Finset GroupPair) (c : GroupPair → ℂ) (l : Joint A a)
    (h : ∀ i x, paired s c (A i) (A i) x = x) (x : W) : paired s c a a x = x := by
  have t := paired_limit s c l l (tendsto_const_nhds (x := x))
  simp only [h] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem target_equivariant [FiniteDimensional ℂ W] (s : Finset GroupPair)
    (c : GroupPair → ℂ) (l : Joint A a)
    (h : ∀ i j u x, paired s c (A i) (A j) (A j u x) = A i u (paired s c (A i) (A j) x))
    (i : ℕ) (u : GroupPair) (x : W) :
    paired s c (A i) a (a u x) = A i u (paired s c (A i) a x) := by
  have t := paired_limit s c (const_joint (A i)) l (l u _ _ (tendsto_const_nhds (x := x)))
  simp only [h] at t
  exact tendsto_nhds_unique t (const_joint (A i) u _ _
    (paired_limit s c (const_joint (A i)) l (tendsto_const_nhds (x := x))))

#print axioms FrameRotation.Joint
#print axioms FrameRotation.const_joint
#print axioms FrameRotation.paired_limit
#print axioms FrameRotation.paired_limit_ident
#print axioms FrameRotation.target_equivariant
end FrameRotation
