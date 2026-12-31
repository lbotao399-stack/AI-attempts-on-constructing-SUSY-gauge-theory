import ChargeLimit.SlantedLine

/-! The tube calculus gives a common first variation, with a real
energy and purely imaginary spatial derivative fixed by reflection. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

namespace Evolution
variable {C : Carrier G} (V : Evolution C S)

def reading (x : D) (z : Four) := ⟪C.eval x,V.flow.act z (C.eval x)⟫_ℂ

lemma analytic (ht : 0 < t) (x : D) :
    DifferentiableAt ℝ (V.reading x) (tick t) := by
  let P := (innerSL ℂ (C.eval x)).comp (ContinuousLinearMap.apply ℂ C.H (C.eval x))
  have hd := V.flow.holomorphic.differentiableAt (future_open.mem_nhds (tick_future ht))
  exact (P.differentiableAt.comp _ hd).restrictScalars ℝ

lemma euclidean (ht : 0 < t) (x : D) (a : Three) :
    V.reading x (tick t + locate a) = G x (S t a x) := by
  change ⟪C.eval x,V.flow.spatial t a (C.eval x)⟫_ℂ = _
  rw [V.action t ht,C.form]

include V in
theorem first_order (ht : 0 < t) (x : D) :
    ∃ L, FirstOrder G S t x L := by
  refine ⟨_,fun s a => (line_derivative (V.analytic ht x).hasFDerivAt
    (tick s + locate a)).congr_of_eventuallyEq ?_⟩
  have hp : ∀ᶠ r : ℝ in 𝓝 0, 0 < t+r*s :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using ht : 0 < t+(0:ℝ)*s))
  filter_upwards [hp] with r hr
  dsimp only [slant]
  rw [← V.euclidean hr,tick_add,tick_mul,locate_smul,smul_add,add_assoc]

end Evolution

namespace FirstOrder
variable {L : Four →L[ℝ] ℂ} {x : D} (h : FirstOrder G S t x L)
include h

lemma time : HasDerivAt (heatEntry G S x) (L (tick 1)).re t := by
  have he : HasDerivAt (slant G S t x 1 0) (L (tick 1)) (t-t) := by
    simpa using h 1 0
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt _ (he.comp_sub_const t t)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp [slant,heatEntry,add_sub_cancel]

lemma dissipation_eq : dissipation G S t x = -(L (tick 1)).re := by
  unfold dissipation
  rw [h.time.deriv]

lemma space (a : Three) : HasDerivAt (orbitEntry G S t a x x) (L (locate a)) 0 := by
  have he : slant G S t x 0 a = orbitEntry G S t a x x :=
    funext fun r => by simp [slant,orbitEntry]
  simpa [he] using h 0 a

lemma imaginary (w : ShiftLaw G S) (hg : Gram G) (ht : 0 < t) (a : Three) :
    L (locate a) = I * ((L (locate a)).im : ℂ) := by
  have he : L (locate a) = -star (L (locate a)) := by
    refine (h.space a).unique ((Polar.reverse_derivative (h.space a)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_))
    dsimp only [orbitEntry]
    rw [neg_smul]
    exact w.swapped hg ht _ _ _
  have hr := congrArg Complex.re he
  simp at hr
  apply Complex.ext <;> simp
  linarith

end FirstOrder
end ChargeLimit.Heat
