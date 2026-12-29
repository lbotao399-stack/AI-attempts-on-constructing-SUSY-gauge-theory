import D4Bridge.AngularColumns
import D4Bridge.TrimGerms
import D4Bridge.StableCoefficients

/-! Expand the angular maps of an arbitrary slot table once, then select an independent sublist of the radial coefficients. The same tail works for every input and pair of fields. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

attribute [local instance] poleAngles_compact
variable {T' : PolynomialRows V d m} {L : V →ₗ[ℂ] SlotSpace m}

variable {O : SlotTable (AngularHilbert d) V m}

def slotCoefficients (O : SlotTable (AngularHilbert d) V m)
    (j : Fin O.n) : MomentRow V d m := angularColumns (O.op j)

def slotSum (O : SlotTable (AngularHilbert d) V m) (t : ℝ) : MomentRow V d m :=
  ∑ j, O.c j t • slotCoefficients O j

def slotSpan (O : SlotTable (AngularHilbert d) V m) :=
  Submodule.span ℂ (Set.range (slotCoefficients O))

theorem slot_finite (O : SlotTable (AngularHilbert d) V m) :
    FiniteDimensional ℂ (slotSpan O) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem slot_value (O : SlotTable (AngularHilbert d) V m) (L : V →ₗ[ℂ] SlotSpace m)
    (v w : V) (p : ModeInput d) (t : ℝ) :
    (O.extend L).value v w p t = rowInputAt p (L v) (L w) (slotSum O t) := by
  rw [slotSum,map_sum]
  change (∑ j : Fin O.n, O.c j t • O.op j p (L v) (L w)) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change _ = O.c j t • angularPolynomial (angularColumns (O.op j)) p (L v) (L w)
  rw [angular_columns]

theorem slot_expansion (O : SlotTable (AngularHilbert d) V m) :
    ∃ T : PolynomialRows V d m,
      (∃ i : Fin T.n → Fin O.n, Function.Injective i ∧ T.c = O.c ∘ i) ∧
      (∀ j, T.coeff j ∈ slotSpan O) ∧
      ∀ᶠ t in atTop, totalRow T t = slotSum O t := by
  obtain ⟨k,i,hi,hb,w,hw,he⟩ := radial_recombine O.c (slotCoefficients O)
  refine ⟨⟨k,O.c ∘ i,w,hb⟩,⟨i,hi,rfl⟩,hw,?_⟩
  exact he.mono fun _ h => h.symm

#print axioms XuGap.NativeSchwartz.slotCoefficients
#print axioms XuGap.NativeSchwartz.slotSum
#print axioms XuGap.NativeSchwartz.slotSpan
#print axioms XuGap.NativeSchwartz.slot_finite
#print axioms XuGap.NativeSchwartz.slot_value
#print axioms XuGap.NativeSchwartz.slot_expansion
end XuGap.NativeSchwartz
