import XuGap.LinearRadial

/-!
# A common weighted family from two independent spacelike expansions

Take the larger of the two kernel orders. Linear combination is made
only after this increase, at the level of actual Wilson words.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V} {p q : Bool} {T t : ℝ}
variable {C}
variable (hs : SingleParity F false s) (hx : x ≠ 0)

structure GradientBasis (C : MultipletChart Z F) (x : Spatial) (s : V) where
  order : ℕ
  basis : Fin 2 → WilsonWord (H →L[ℂ] H)
  law : ∀ i, WilsonAlong J order (basis i) (C.logN x s (F.oneForm (spaceVector x) (spinUnit i)))

def ShortGradient (C : MultipletChart Z F) (x : Spatial) (s : V) :=
  ∀ i, Nonempty (ShortExpansion J (C.logN x s (F.oneForm (spaceVector x) (spinUnit i))))

include hs hx in
theorem ShortGradient.realize (b₀ : ShortGradient C x s) : Nonempty (GradientBasis C x s) := by
  obtain ⟨m,A,hA⟩ := MultipletChart.short_N hs hx (b₀ 0).some
  obtain ⟨n,B,hB⟩ := MultipletChart.short_N hs hx (b₀ 1).some
  refine ⟨max m n,![A.post (J.lower (max m n-m)),B.post (J.lower (max m n-n))],?_⟩
  intro i
  fin_cases i
  · exact hA.enlarge (le_max_left _ _)
  exact hB.enlarge (le_max_right _ _)

variable (w : GradientBasis C x s)

def GradientBasis.family (z : WeylPair) :=
  ((w.basis 0).times (z 0)).join ((w.basis 1).times (z 1))

def GradientBasis.pencil (t : ℝ) := spinColumn fun i => (w.basis i).field t

theorem GradientBasis.field (z : WeylPair) (t : ℝ) :
    (w.family z).field t = w.pencil t z := by
  rw [family,WilsonWord.join_apply,WilsonWord.times_apply,WilsonWord.times_apply]
  rfl

include hx in
theorem GradientBasis.along (z : WeylPair) :
    WilsonAlong J w.order (w.family z) (C.logN x s (F.oneForm (spaceVector x) z)) := by
  intro c hc t ht
  rw [family,WilsonWord.join_apply,WilsonWord.times_apply,WilsonWord.times_apply,
    map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    w.law 0 c hc t ht,w.law 1 c hc t ht,C.logN_sum hx s _ _ z]

#print axioms XuGap.ShortGradient.realize
#print axioms XuGap.GradientBasis.field
#print axioms XuGap.GradientBasis.along

end XuGap
