import ChargeLimit.WordReturn

/-! Conditions on Gram entries alone yield a canonical realization
and identify every realization on the same carrier. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

structure EuclideanWords (G : Entries D) (S : ℝ → Three → D → D) : Prop where
  gram : Gram G
  shifts : ShiftLaw G S
  test : StepTest G S

structure Evolution (C : Carrier G) (S : ℝ → Three → D → D) where
  flow : Flow C.H
  full : Nondegenerate flow
  action : ∀ t, 0 < t → ∀ a x, flow.spatial t a (C.eval x) = C.eval (S t a x)

namespace ShiftLaw
variable (h : ShiftLaw G S) (C : Carrier G) (hd : StepTest G S)

def flow (h : ShiftLaw G S) (C : Carrier G) (hd : StepTest G S) : Flow C.H :=
  ((h.equations C).calculus ((h.test_iff C).mpr hd)).flow

theorem matches_step : Matches (h.step C) (h.flow C hd) :=
  ((h.equations C).represents ((h.test_iff C).mpr hd)).matches

def evolution (h : ShiftLaw G S) (C : Carrier G) (hd : StepTest G S) : Evolution C S where
  flow := h.flow C hd
  full := (h.matches_step C hd).nondegenerate (h.equations C)
  action t ht a x := by rw [h.matches_step C hd t ht,h.action C ht]

end ShiftLaw

def EuclideanWords.evolution (w : EuclideanWords G S) : Evolution w.gram.carrier S :=
  w.shifts.evolution w.gram.carrier w.test

namespace Evolution
variable {C : Carrier G} (V : Evolution C S)

def model : Model V.flow (wordNorm G) S where
  toWords := C.words
  length := C.length
  move := V.action
  reflect := fun _ ht => V.full.reflected ht

theorem matches_step (h : ShiftLaw G S) : Matches (h.step C) V.flow := by
  intro t ht a
  exact ContinuousLinearMap.ext (congrFun
    (C.words.total.equalizer (V.flow.spatial t a).continuous (h.step C t a).continuous
      (funext fun x => (V.action t ht a x).trans (h.action C ht a x).symm)))

include V in
lemma contraction (ht : 0 < t) (a : Three) (x : D) :
    wordNorm G (S t a x) ≤ wordNorm G x := by
  rw [← C.length,← C.length,← V.action t ht]
  exact contract_vec (V.flow.spatial_norm ht a) _

include V in
theorem shifts : ShiftLaw G S where
  reflect t ht a x y := by
    rw [← C.form,← C.form,← V.action t ht,← V.action t ht,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      V.full.spatial_star ht]
  sum s t hs ht a b x y := by
    rw [← C.form,← C.form,← V.action _ (add_pos hs ht),← V.action s hs,← V.action t ht,
      V.flow.spatial_join hs ht]
    rfl
  growth := slow_of_bounded fun x => ⟨_,fun _ ht => V.contraction ht 0 x⟩
  origin x := by
    have hh := (tendsto_const_nhds (x:=C.eval x)).inner (𝕜:=ℂ) (V.full.tick (C.eval x))
    rw [C.form] at hh
    refine ((Complex.continuous_re.tendsto _).comp hh).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [← C.form,← V.action t ht,Flow.spatial,locate_zero,add_zero]
    rfl

theorem unique (U : Evolution C S) {z : Four} (hz : z ∈ future) :
    V.flow.act z = U.flow.act z :=
  (V.matches_step V.shifts).unique (U.matches_step V.shifts) hz

include V in
theorem words : EuclideanWords G S :=
  ⟨C.gram,V.shifts,(V.shifts.test_iff C).mp
    ((V.matches_step V.shifts).necessary V.full).2⟩

end Evolution

theorem words_iff (G : Entries D) (S : ℝ → Three → D → D) :
    EuclideanWords G S ↔ ∃ C : Carrier G, Nonempty (Evolution C S) :=
  ⟨fun w => ⟨_,⟨w.evolution⟩⟩,fun ⟨_,⟨v⟩⟩ => v.words⟩

end ChargeLimit.Heat
