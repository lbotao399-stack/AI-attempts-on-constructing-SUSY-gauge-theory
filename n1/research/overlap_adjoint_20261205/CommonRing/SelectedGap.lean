import CommonRing.RegisteredStress
import CommonRing.RegistryGap
import CommonRing.RawPair
import CommonRing.MarkedHistory

/-! The dotted primitive and the stress tensor come from the same action and
the same current. The periodic lower bound and the selected sector involve
one common scalar pair. No sign of the selected one-point function is fixed. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 5200000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
    RawPair.ug RawPair.um RawPair.uf AngularReference.norm AngularReference.inner
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    (C : CommonRead F S ξ) (B : RawPair C) (M : MarkedHistory C.separated)
    {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : ActualRNU18Registry J W Λ} {q bar : Fin 2 → Module.End ℂ W}
    (L : MatrixLabels G.sector) (b : RegistryWard G q bar)
    (T : ThinAction F q bar) (U : ThinShell F.density) (R : CurrentEntries G T)
local notation "K" => b.labels
local notation "FA" => measuredAnchors L b T U R
local notation "LC" => ActualFreeLabelClosure.fromTagged G.sector.fields b.parity L.smear (fun _ _ _ => rfl)
local notation "CT" => actualFaithfulChart G.sector K FA (LC)
local notation "lab₀" => actualFaithfulLabel G.sector K FA
local notation "sc₀" => T.send F.φ
local notation "ev₀" => taggedSlot G.sector K FA L.smear (fun _ _ _ => rfl) b.parity false

variable [MeasurableSpace Λ]
def original_columns
    (a : ScalarReference (CT) (lab₀ (false,sc₀)))
    (same : T.send C.one = R.one)
    (cols : MeasuredColumns B.a (fun j => B.op j B.mean)
      (sendWithUnit (lab₀ (false,T.send C.one)) ((ev₀).comp (T.send.comp C.inc)))
      a.angle.O (lab₀ (false,sc₀))) :
    OriginalScalarColumns B.table G.sector K FA L.smear (fun _ _ _ => rfl) b.parity
      bar a.angle.O (sc₀) R.one where
  send := T.send.comp C.inc
  lift := T.r • (T.send.comp C.pre)
  change y f := by
    rw [LinearMap.comp_apply,C.image,T.right,LinearMap.smul_apply,
      LinearMap.comp_apply,map_smul]
  columns := by
    rw [same] at cols
    exact cols

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

theorem selected_gap
    (a : ScalarReference (CT) (lab₀ (false,sc₀)))
    (unit : T.send C.one = R.one)
    (columns : MeasuredColumns B.a (fun j => B.op j B.mean)
      (sendWithUnit (lab₀ (false,T.send C.one)) ((ev₀).comp (T.send.comp C.inc)))
      a.angle.O (lab₀ (false,sc₀)))
    (test : wordStress G.sector T.tensor (registryWord G))
    (shell : CutSamples a (false,sc₀)) :
    0 < M.weight ∧ 0 < M.margin ∧ M.margin ≤ ξ.re ∧ 0 < ξ.re ∧
    M.margin ≤ (G.scalar (false,sc₀)).re ^ 2 ∧
    (G.scalar (false,sc₀))^2 = ξ ∧ G.scalar (false,sc₀) ≠ 0 ∧
    bothOriginalWindows (CT) ∧
    (∃ e : ActualFaithfulFieldSpace G.sector.fields K FA ≃ₗ[ℂ] W,
      (∀ f p v, (actualFaithfulPointMultiplet G.sector.fields K FA).smear f p v =
      (G.sector.fields.smear (p,e v) f.val).act) ∧
      OriginalD6PointDecay G.sector (nativeE1TensorLabel G.sector K FA e)) ∧
    ∃ d : ℝ, 0 < d ∧ G.sector.fields.susy.P 0 G.Ω = 0 ∧
      (∀ j, G.sector.fields.susy.Q j G.Ω = 0 ∧ G.sector.fields.susy.bar j G.Ω = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(G.Ω : H),v⟫_ℂ • (G.Ω : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(G.Ω : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨hw,hb,hlo,hp⟩ := M.positive
  have h := gap_from_registered_columns B.table G K FA L.smear (fun _ _ _ => rfl)
    b.parity L.injective (even_column L b.parity) q bar (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    T.current (measuredAnchors.current L b T U R)
    (fun i j => fixed_odd_zero L b.parity _ (R.fixed i j)) T.stress
    (registeredDagger L b.parity R.same) (registered_conjugate b.parity R.same)
    T.blocks (registered_stress_ward L b T U R test)
    (sc₀) R.one (measuredAnchors.scalar L b T U R) (measuredAnchors.unit L T R) a
    (original_columns C B L b T U R a unit columns) shell hp
  refine ⟨hw,hb,hlo,hp,hlo.trans ?_,h⟩
  rw [← h.1,pow_two,Complex.mul_re,pow_two]
  exact sub_le_self _ (mul_self_nonneg _)

#print axioms XuGap.NativeSchwartz.original_columns
#print axioms XuGap.NativeSchwartz.selected_gap
end XuGap.NativeSchwartz
