import NativeWindow.Corr
import NativeWindow.LabelsLim

/-! Retain the period-dependent currents, the factor κ, and both limiting hypotheses in the half-flux formula. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
open FieldNodes Energy LatticeDag.Action LatticeDag.NameList

theorem fixed_two (R : Renormalization tr) {v w : Label}
    (a : window (m i) v = v) (b : window (m i) w = w) (N : ℕ) (f g : Test) :
    (truncate R m).corr i N ![v,w] ![f,g] = R.corr i N ![v,w] ![f,g] := by
  rw [ordinary]
  have e : (fun j => window (m i) (![v,w] j)) = ![v,w] := by
    funext j
    fin_cases j
    · exact a
    · exact b
  rw [e]

theorem flux_formula (p : Tendsto m atTop atTop) {names : Names}
    (h : FluxFormulaHalf D names) : FluxFormulaHalf (notes D m) names := by
  obtain ⟨κ,C,U,b,l,z⟩ := h
  refine ⟨κ,C,U,b,l,?_⟩
  intro μ α α' f g t u
  have y : ∀ᶠ i in atTop, ∀ ν, window (m i) (-(sg ν • ρ (U i ν α'))) =
      -(sg ν • ρ (U i ν α')) :=
    eventually_all.mpr fun ν => family_fixed p ((l ν α').mirror (sg ν))
  filter_upwards [z μ α α' f g t u,y,family_fixed p (l μ α)] with i a e w
  intro r s q x v
  refine (a r s q x v).congr' (Eventually.of_forall fun N => Finset.sum_congr rfl fun ν _ => ?_)
  exact (fixed_two D.R (e ν) w N _ _).symm

end NativeWindow

#print axioms NativeWindow.fixed_two
#print axioms NativeWindow.flux_formula
