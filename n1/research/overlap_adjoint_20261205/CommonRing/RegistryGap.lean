import CommonRing.CommonGap
import XuGap.ActualCommonRNU18Registry

/-! The point form, vacuum, translations and cuts are those of the original registered fields. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 4000000
set_option maxRecDepth 5400

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {S : NeutralShell E Y} {ξ : ℂ}
attribute [local instance] CommonPairTable.ug CommonPairTable.um CommonPairTable.uf
variable {P : SeparatedVariation S ξ} (T : CommonPairTable P)
variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (G : ActualRNU18Registry J W Λ)
variable
    (K : ActualOperators8Labels G.sector.fields) (A : ActualFreeFZAnchors G.sector.fields)
    (R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ J.resolution.smooth)
    (read : ∀ f p w, R f p w = (G.sector.fields.smear (p,w) f.val).act)
    (tag : ∀ i, G.sector.fields.parity i = i.1)
    (detect : ∀ w : W, (∀ f p, R f p w = 0) → w = 0)
    (even : ∀ w : W, ∃ u : W, ∀ f, R f false u = R f false w ∧ R f true u = 0)
    (q bar : Fin 2 → Module.End ℂ W)
    (hq : ∀ i p w, K.qLabel i (p,w) = (!p,q i w))
    (hb : ∀ i p w, K.barLabel i (p,w) = (!p,bar i w))
    (j₀ : Fin 2 → Fin 2 → W)
    (hj : ∀ i j, A.J i j = Finsupp.single (false,j₀ i j) 1)
    (je : ∀ i j f, R f true (j₀ i j) = 0)
    (U : SpinStress W)
    (M : W →ₛₗ[starRingEnd ℂ] W)
    (hM : ∀ p w, G.sector.fields.conjugate (p,w) = (p,M w))

local notation "LC" => ActualFreeLabelClosure.fromTagged G.sector.fields tag R read
local notation "CT" => actualFaithfulChart G.sector K A (LC)

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
local notation "label" => actualFaithfulLabel G.sector K A
attribute [local instance] AngularReference.norm AngularReference.inner

include detect even hq hb hj je hM in
theorem gap_from_registered_columns
    (blocks : ActualCommonFullStressBlocks (fun i => descentPhase • q i)
      (fun i => descentPhase • bar i) (actualCommonClassDeriv q bar) j₀ U (κ := 2))
    (ward : ActualOriginalStressWard (Z := G.sector) (fun j => (false,upperStress U j 0)))
    (i j : W)
    (scalar : ∀ f, R f false i = (A.fz f).scalar)
    (one : ∀ f, R f false j = (∫ x, f.val x) • 1)
    (a : ScalarReference (CT) (label (false,i)))
    (src : OriginalScalarColumns T G.sector K A R read tag bar a.angle.O i j)
    (shell : CutSamples a (false,i))
    (pos : 0 < ξ.re) :
    (G.scalar (false,i))^2 = ξ ∧ G.scalar (false,i) ≠ 0 ∧
    bothOriginalWindows (CT) ∧
    (∃ e : ActualFaithfulFieldSpace G.sector.fields K A ≃ₗ[ℂ] W,
      (∀ f p v, (actualFaithfulPointMultiplet G.sector.fields K A).smear f p v =
      (G.sector.fields.smear (p,e v) f.val).act) ∧
      OriginalD6PointDecay G.sector (nativeE1TensorLabel G.sector K A e)) ∧
    ∃ d : ℝ, 0 < d ∧ G.sector.fields.susy.P 0 G.Ω = 0 ∧
      (∀ j, G.sector.fields.susy.Q j G.Ω = 0 ∧ G.sector.fields.susy.bar j G.Ω = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(G.Ω : H),v⟫_ℂ • (G.Ω : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(G.Ω : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  have sq : (G.scalar (false,i))^2 = ξ :=
    tagged_square T G.sector K A R read tag bar hb i j scalar one a src shell
  refine ⟨sq,?_,gap_from_common_columns T G.sector K A R read tag detect even q bar hq hb
    j₀ hj je U M hM blocks ward i j scalar one a src shell pos⟩
  intro hz
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at sq
  rw [← sq] at pos
  exact lt_irrefl _ pos

#print axioms XuGap.NativeSchwartz.gap_from_registered_columns
end XuGap.NativeSchwartz
