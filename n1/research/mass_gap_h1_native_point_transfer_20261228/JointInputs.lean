import D4Bridge.RightMotion
import XuGap.PolynomialSmear

/-! A closed real space of pairs of bounded operators. Each approximant
uses one polynomial and its actual adjoint on the same input band.
There is no cutoff on the output. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

def polynomialInputs (X : ContinuumSector S Λ ι) (O : Set Momentum) (p : Bool) (d : ℝ) :
    Submodule ℝ ((H →L[ℂ] H) × (H →L[ℂ] H)) where
  carrier := {a | ∃ F, LocalCorePair X.fields O p F ∧ a = (F.inputOp d,F.reverse.inputOp d)}
  zero_mem' := by
    let Z : CoreField S.resolution.smooth := ⟨0,0,fun u v => by simp⟩
    exact ⟨Z,⟨.zero _,.zero _⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨F.plus G,⟨hF.1.add hG.1,hF.2.add hG.2⟩,rfl⟩
  smul_mem' := by
    rintro c _ ⟨F,hF,rfl⟩
    refine ⟨F.scaled c,⟨.scale _ hF.1,.scale _ hF.2⟩,?_⟩
    apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro v
    · change c • F.inputOp d v = _
      rw [CoreField.input_value,CoreField.input_value]
      simp only [CoreField.scaled,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
        Complex.coe_smul]
    · change c • F.reverse.inputOp d v = _
      rw [CoreField.input_value,CoreField.input_value]
      simp only [CoreField.scaled,CoreField.reverse,LinearMap.smul_apply,
        Submodule.coe_smul_of_tower,Complex.conj_ofReal,Complex.coe_smul]

def inputPair (X : ContinuumSector S Λ ι) (O : Set Momentum) (p : Bool) (d : ℝ)
    (A B : H →L[ℂ] H) : Prop :=
  (A,B) ∈ (polynomialInputs X O p d).topologicalClosure

theorem inputPair_limit {f g : ℕ → H →L[ℂ] H}
    (a : ∀ n, inputPair X O p d (f n) (g n))
    (u : Tendsto f atTop (𝓝 A)) (v : Tendsto g atTop (𝓝 B)) :
    inputPair X O p d A B :=
  isClosed_closure.mem_of_tendsto (u.prodMk_nhds v) (Eventually.of_forall a)

theorem inputPair_near (a : inputPair X O p d A B) {ε : ℝ} (he : 0 < ε) :
    ∃ G, LocalCorePair X.fields O p G ∧
      ‖A - G.inputOp d‖ < ε ∧ ‖B - G.reverse.inputOp d‖ < ε := by
  obtain ⟨y,⟨G,hG,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp
    (show (A,B) ∈ closure (polynomialInputs X O p d : Set _) from a) ε he
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm] at hy
  exact ⟨G,hG,hy⟩

theorem real_pair_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Submodule ℝ (E × E)) (hp : IsClosed (P : Set (E × E)))
    {f g : ℝ → E} (a : ∀ t, (f t,g t) ∈ P)
    (hf : Continuous f) (hg : Continuous g)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    (∫ t, f t, ∫ t, g t) ∈ P := by
  letI : CompleteSpace P := hp.completeSpace_coe
  let u (t : ℝ) : P := ⟨(f t,g t),a t⟩
  have hu : Continuous u := (hf.prodMk hg).subtype_mk _
  have hc : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact (cf.union cg)
    intro t ht
    by_contra hn
    simp only [mem_union,not_or] at hn
    apply ht
    exact Subtype.ext (Prod.ext (not_ne_iff.mp fun hv => hn.1 (subset_tsupport f hv))
      (not_ne_iff.mp fun hv => hn.2 (subset_tsupport g hv)))
  have hi := hu.integrable_of_hasCompactSupport hc (μ := volume)
  have he : (∫ t, (f t,g t)) = (∫ t, f t, ∫ t, g t) :=
    integral_pair (hf.integrable_of_hasCompactSupport cf) (hg.integrable_of_hasCompactSupport cg)
  change (∫ t, f t, ∫ t, g t) ∈ (P : Set _)
  rw [← he]
  change (∫ t, P.subtypeL (u t)) ∈ _
  rw [P.subtypeL.integral_comp_comm hi]
  exact Subtype.property _

theorem inputPair_integral {f g : ℝ → H →L[ℂ] H}
    (a : ∀ t, (f t,g t) ∈ polynomialInputs X O p d)
    (hf : Continuous f) (hg : Continuous g)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    inputPair X O p d (∫ t, f t) (∫ t, g t) := by
  exact real_pair_integral _ (polynomialInputs X O p d).isClosed_topologicalClosure
    (fun t => subset_closure (a t)) hf hg cf cg

#print axioms XuGap.NativeSchwartz.real_pair_integral
#print axioms XuGap.NativeSchwartz.polynomialInputs
#print axioms XuGap.NativeSchwartz.inputPair
#print axioms XuGap.NativeSchwartz.inputPair_limit
#print axioms XuGap.NativeSchwartz.inputPair_near
#print axioms XuGap.NativeSchwartz.inputPair_integral
end XuGap.NativeSchwartz
