import ChargeLimit.LowerWords
import ChargeLimit.WordUnitary

/-! The Euclidean norm test transfers in both directions along a
generating lower family. Only its shifted Gram classes matter. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
variable {D₀ : Type} [AddCommGroup D₀] [Module ℂ D₀]
    {G₀ : Entries D₀} {S₀ : ℝ → Three → D₀ → D₀} {j : D₀ → D}

namespace Generation
variable (h : Generation G₀ G j) (k : Compatible G S₀ S j)
include h k

lemma on_lower (C : Carrier G) (w : ShiftLaw G S) (ht : 0 < t) (a : Three) (x : D₀) :
    w.step C t a (h.lower C x) = h.lower C (S₀ t a x) :=
  (w.action C ht a (j x)).trans (h.step C k ht a x)

theorem test_iff (C : Carrier G) (w : ShiftLaw G S) : StepTest G S ↔ StepTest G₀ S₀ := by
  have hn (x : D₀) : ‖h.lower C x‖ = wordNorm G₀ x := (h.carrier C).length x
  rw [← w.test_iff C]
  constructor
  · intro d t ht a ha x
    have he := d t ht a ha (h.lower C x)
    rwa [h.on_lower k C w ht,h.on_lower k C w ht,← map_sub,← map_sub,
      hn,hn] at he
  intro d t ht a ha v
  refine (show DenseRange (h.lower C) from h.dense C).induction_on
    (p:=fun v : C.H => ‖w.step C t a v - w.step C t 0 v‖ ≤ ‖v - w.step C t 0 v‖)
    v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [h.on_lower k C w ht,h.on_lower k C w ht,← map_sub,← map_sub,
    hn,hn]
  exact d t ht a ha x

def lower_evolution (h : Generation G₀ G j) (k : Compatible G S₀ S j)
    {C : Carrier G} (V : Evolution C S) : Evolution (h.carrier C) S₀ where
  flow := V.flow
  full := V.full
  action _ ht a x := (V.action _ ht a (j x)).trans (h.step C k ht a x)

theorem words_iff (hg : Gram G) (w : ShiftLaw G S) :
    EuclideanWords G S ↔ EuclideanWords G₀ S₀ :=
  ⟨fun b => (h.lower_evolution k b.evolution).words,
    fun b => ⟨hg,w,(h.test_iff k hg.carrier w).mpr b.test⟩⟩

end Generation
end ChargeLimit.Heat
