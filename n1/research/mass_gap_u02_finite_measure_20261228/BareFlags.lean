import XuGap.OriginalDecomposition

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The microscopic chord flags on all incident plaquettes
-/

open scoped Matrix.L2OpNorm
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1GaugeAdmissionU01
open MeasureTheory

def onFace {n : ℕ} [NeZero n] (x y : Site n) (μ ν : Fin 4) :=
  x = y ∨ x = advance y μ ∨ x = advance y ν ∨ x = advance (advance y μ) ν

variable (r : XuGap.ActualU1FiniteRegulator) (t : ℝ)

def bareFlag (x : Site r.geometry.n) : Set r.gaugeConfig :=
  {U | ∃ (y : Site r.geometry.n) (μ ν : Fin 4), μ < ν ∧ onFace x y μ ν ∧
    t < ‖(1:Mat2) - plaquette U y μ ν‖}

theorem flag_open (x : Site r.geometry.n) : IsOpen (bareFlag r t x) := by
  rw [isOpen_iff_forall_mem_open]
  rintro U ⟨y,μ,ν,hμ,hx,hU⟩
  have h : Continuous (fun V : r.gaugeConfig => ‖(1:Mat2) - plaquette V y μ ν‖) :=
    (continuous_const.sub (plaquette_continuous y μ ν)).norm
  exact ⟨_,fun V hV => ⟨y,μ,ν,hμ,hx,hV⟩,isOpen_lt continuous_const h,hU⟩

theorem all_good_iff (U : r.gaugeConfig) :
    (∀ x, U ∉ bareFlag r t x) ↔
      ∀ (y : Site r.geometry.n) (μ ν : Fin 4), μ < ν →
        ‖(1:Mat2) - plaquette U y μ ν‖ ≤ t := by
  constructor
  · intro h y μ ν hμ
    exact le_of_not_gt (fun h₁ => h y ⟨y,μ,ν,hμ,Or.inl rfl,h₁⟩)
  · rintro h x ⟨y,μ,ν,hμ,_,ht⟩
    exact (not_lt_of_ge (h y μ ν hμ)) ht

theorem no_flag_past_collar (ht : 1/120 ≤ t) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) : ∀ x, U ∉ bareFlag r t x :=
  (all_good_iff r t U).mpr (fun y μ ν hμ =>
    (actual_plaquette_admitted r.beta U ha y μ ν hμ).le.trans ht)

theorem bare_decomposition (q : XuGap.ActualU1FiniteSourceRequest r) (h : InDomain r q) :
    XuGap.actualU1SourceFunctional r q =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : Site r.geometry.n → Bool, contribution r q
            (indexSector r k j ∩ patternSet r (bareFlag r t) p) :=
  native_flags r q (bareFlag r t) (fun x => (flag_open r t x).measurableSet) h

theorem flagged_contact (q : XuGap.ActualU1FiniteSourceRequest r) (hq : InDomain r q)
    (u g : r.gaugeConfig → r.slots → ℂ) (hu : Covered r u) (hg : Covered r g) :
    XuGap.actualU1SourceFunctional r (insertEquation r q u g) =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : Site r.geometry.n → Bool,
            ∫ U in indexSector r k j ∩ patternSet r (bareFlag r t) p,
              (eqDual r (g U) ⬝ᵥ u U) * sourceDensity r q U -
                ∑ a, (eqDual r (g U) ⬝ᵥ q.rows U a) *
                  sourceDensity r (replaceSource r q u a) U ∂linkMeasure r.geometry.n := by
  rw [bare_decomposition r t _ (covered_insert r u g q hq hu hg)]
  simp only [contribution_contact]

#print axioms XuGap.OriginalMeasure.flag_open
#print axioms XuGap.OriginalMeasure.all_good_iff
#print axioms XuGap.OriginalMeasure.no_flag_past_collar
#print axioms XuGap.OriginalMeasure.bare_decomposition
#print axioms XuGap.OriginalMeasure.flagged_contact

end XuGap.OriginalMeasure
