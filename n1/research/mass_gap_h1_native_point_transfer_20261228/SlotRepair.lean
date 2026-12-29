import D4Bridge.SlotExpansion

/-! The finite comparison set is chosen on the original, possibly redundant, rows. The subset of radial germs can be selected afterwards. -/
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

def slotDefects (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (O : SlotTable (AngularHilbert d) V m) : Prop :=
  letI := slot_finite O
  ∀ p ∈ rowSamples P A P₀ (slotSpan O),
    exponentialTail (fun t => rowComparison P A P₀ p (slotSum O t))

theorem repair_slots (h : slotDefects P A P₀ O) (mem : ∀ j, T.coeff j ∈ slotSpan O)
    (eq : ∀ᶠ t in atTop, totalRow T t = slotSum O t) :
    ∃ q, EuclideanRows P A (remapRows T q) ∧ smallChange T (remapRows T q) := by
  letI := slot_finite O
  let M := rowComparison (d := d) P A P₀
  refine ⟨repairMap (slotSpan O) M,rows_of_comparisons (P₀ := P₀) ?_,?_⟩
  · intro j p
    exact (repair_exact M (mem j)).2 p
  · unfold smallChange
    simp only [total_remap]
    apply repair_tail (W := slotSpan O) (L := M) (x := totalRow T)
    intro p hp
    obtain ⟨b,δ,hd,hb⟩ := h p hp
    refine ⟨b,δ,hd,?_⟩
    filter_upwards [hb,eq] with t ht he
    rw [he]
    exact ht

theorem slot_match (L : V →ₗ[ℂ] SlotSpace m)
    (eq : ∀ᶠ t in atTop, totalRow T t = slotSum O t) :
    ∀ᶠ t in atTop, ∀ (v w : V) (p : ModeInput d),
      (T.table.extend L).value v w p t = (O.extend L).value v w p t := by
  filter_upwards [eq] with t he v w p
  rw [value_row,slot_value,he]

theorem slot_integrable (h : (O.extend L).integrable)
    (hi : ∃ i : Fin T.n → Fin O.n, Function.Injective i ∧ T.c = O.c ∘ i) :
    (T.table.extend L).integrable := by
  rw [series_integrable]
  obtain ⟨i,_,e⟩ := hi
  rw [e]
  intro j t ht
  exact h (i j) t ht

#print axioms XuGap.NativeSchwartz.slotDefects
#print axioms XuGap.NativeSchwartz.repair_slots
#print axioms XuGap.NativeSchwartz.slot_match
#print axioms XuGap.NativeSchwartz.slot_integrable
end XuGap.NativeSchwartz
