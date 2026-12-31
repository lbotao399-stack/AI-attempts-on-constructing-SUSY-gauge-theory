import ChargeLimit.LeastNorm
import ChargeLimit.Measured

/-! Choose a minimum-norm Ward triple as a Borel function of
the countably many ordered measurements. The norm on the three
complex coordinates is the maximum norm. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical Monomials

variable (B : TestFamily)

lemma continuous_combine (k : Kind) (t : ℂ) :
    Continuous (fun p : (Fin 5 → ℂ) × Fit => combine k p.1 (p.2 0) (p.2 1) (p.2 2) t) := by
  cases k <;> simp only [Monomials.combine] <;> fun_prop

def solutions : Set (Measurements B × Fit) := {p | zero B p.1 p.2}

lemma continuous_energy : Continuous (fun p : Measurements B × Fit => energy B p.1 p.2) := by
  have hf : Continuous (fun p : Measurements B × Fit => (p.1.2,p.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  have h := Complex.continuous_re.comp ((continuous_combine .mixed 0).comp hf)
  exact h

lemma continuous_row (q : B.MomentEquation) :
    Continuous (fun p : Measurements B × Fit => row B p.1 q p.2) := by
  have hf : Continuous (fun p : Measurements B × Fit => (p.1.1 q,p.2)) :=
    ((continuous_apply q).comp continuous_fst.fst).prodMk continuous_snd
  have h := (continuous_combine (Moment.kind q.1.val.2.2) 1).comp hf
  exact h

theorem closed_solutions : IsClosed (solutions B) := by
  unfold solutions zero
  rw [Set.setOf_and,Set.setOf_forall]
  exact (isClosed_eq (continuous_energy B) continuous_const).inter
    (isClosed_iInter fun q => isClosed_eq (continuous_row B q) continuous_const)

def select (a : Measurements B) : Fit := Selection.least (solutions B) a

theorem select_measurable : Measurable (select B) :=
  Selection.measurable_least (closed_solutions B)

theorem select_minimal {a : Measurements B} (h : ∃ x, zero B a x) :
    zero B a (select B a) ∧ ∀ x, zero B a x → ‖select B a‖ ≤ ‖x‖ :=
  Selection.least_spec (closed_solutions B) h

variable {R : QuantumTheory} (W : IsWightman R) (hi : Interacting R)

def coefficients (R : QuantumTheory) : Fit := select B (measurements B (sector R))

def laws (W : IsWightman R) (x : Fit) := WardData (kin W) (x 0) (x 1) (x 2)

include hi in
theorem selected_laws (h : Passes B (measurements B (sector R))) :
    laws W (coefficients B R) ∧ ∀ x, laws W x → ‖coefficients B R‖ ≤ ‖x‖ := by
  obtain ⟨z,y,w,hz⟩ := (sector_iff B W hi).mp h
  obtain ⟨h₁,h₂⟩ := select_minimal B ⟨![z,y,w],(sector_zero B W hi _).mpr hz⟩
  exact ⟨(sector_zero B W hi _).mp h₁,fun x hx => h₂ x ((sector_zero B W hi x).mpr hx)⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

theorem coefficients_measurable (hw : ∀ᵐ s ∂P, IsWightman (T s)) (hm : OrderedMeasurable P T) :
    AEMeasurable (fun s => coefficients B (T s)) P :=
  (select_measurable B).comp_aemeasurable (bank_measurable hw hm B)

/-- The measurable version may differ on one null set only. -/
theorem measurable_choice (hs : SectorTests B P T) (hm : OrderedMeasurable P T) :
    ∃ x : S → Fit, Measurable x ∧
      ∀ᵐ s ∂P, ∃ V : IsWightman (T s), Interacting (T s) ∧ laws V (x s) ∧
        ∀ y, laws V y → ‖x s‖ ≤ ‖y‖ := by
  have ha := coefficients_measurable B (hs.mono fun _ => And.left) hm
  refine ⟨_,ha.measurable_mk,?_⟩
  filter_upwards [hs,ha.ae_eq_mk] with s hh he
  obtain ⟨V,hI,hp⟩ := hh
  rw [← he]
  exact ⟨V,hI,selected_laws B V hI hp⟩

end ChargeLimit.Ordered
