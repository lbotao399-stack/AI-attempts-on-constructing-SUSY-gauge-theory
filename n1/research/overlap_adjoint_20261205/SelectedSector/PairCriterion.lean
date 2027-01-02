import SelectedSector.LongTest
import SelectedSector.SlabSeparation
import SelectedSector.PairExperiment

/-! Fixed-width, ordered chiral fluctuation criterion. The finite
comparison contains no unknown continuum scalar. It is equivalent
to a vector identity, without assuming a gap or extremality. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}
variable {a : OriginalRealCompactTest} (hc : Chiral R.fields i) (ha : (∫ x, a.val x) = 1)
variable {D₁ K : Type*} {p : Filter D₁} {c : D₁ → Filter K}
    {f : D₁ → K → List (Insert (Bool × W)) → ℂ}

include hc ha in
theorem Primary.expectation :
    PairValue R.fields i ⟪(R.Ω:H),ordered R.fields i a a⟫_ℂ := by
  intro b e hb he
  change ⟪(R.Ω:H),ordered R.fields i b e⟫_ℂ = _
  rw [←R.ground,(S.cut_band 0).hermitian,(S.cut_band 0).hermitian,
    hc.square (R.generator 0) R.ground R.translates a b e ha hb he,
    hc.square (R.generator 0) R.ground R.translates a a a ha ha ha]

def ReflectedTest (p : Filter D₁) (c : D₁ → Filter K)
    (f : D₁ → K → List (Insert (Bool × W)) → ℂ) (i j : Bool × W) (h k : ℕ) : Prop :=
  LongTest p c (fun n d t => f d t (place h k 0 (reflectedPair i j n)))
    (fun d t => f d t (place h k 0 (originPair i)))

include hc ha in
theorem Primary.reflected_iff [p.NeBot] [∀ d, (c d).NeBot]
    (u : SlabLimits R.M R.Ω p c f) (h k : ℕ) :
    ReflectedTest p c f i (R.reverseLabel i) h k ↔
      S.cut 0 (ordered R.fields i a a) =
        ⟪(R.Ω:H),ordered R.fields i a a⟫_ℂ • (R.Ω:H) := by
  have e := u h k (originPair i)
  have he := R.slab_pair hc (R.expectation hc ha) h k
    ⟨i,0,0,0⟩ ⟨i,0,0,0⟩ rfl rfl
  unfold originPair at e
  rw [he] at e
  unfold ReflectedTest originPair
  rw [long_iff (fun n => u h k (reflectedPair i (R.reverseLabel i) n))
    (R.fixed_limit hc ha h k) e,Complex.ofReal_re]
  exact ground_variance R.normalized R.ground

#print axioms XuGap.SelectedSector.Primary.expectation
#print axioms XuGap.SelectedSector.ReflectedTest
#print axioms XuGap.SelectedSector.Primary.reflected_iff
end XuGap.SelectedSector
