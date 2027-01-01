import SeaDisk.PowersOfTwo
import SeaDisk.FromReference
import SeaDisk.Window

/-! Equivalence of the sparse one-sided tests with a complex zero-free disk and uniform absolute control of every slot word. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem Upper.dyadic (h : Upper tr i) : Dyadic tr i := by
  obtain ⟨b,p⟩ := h
  refine ⟨b,?_⟩
  filter_upwards [p] with N g
  exact fun k _ => g (testOrder _ k) (min_le_left _ _)

theorem Dyadic.global_bound (h : Dyadic tr i) : GlobalBound tr i := by
  obtain ⟨b,p⟩ := h
  refine ⟨b*2,?_⟩
  filter_upwards [p,scale_ge tr 1] with N g v
  intro j hj
  have he := (tr.lattice i N).even
  rcases j.eq_zero_or_pos with rfl|a
  · simp [moment_zero he]
  obtain ⟨u,s,q⟩ := test_window a hj
  apply (global_upper he _ _ _).mpr
  apply le_trans (from_later he _ s (min_le_left _ _) (g _ u))
  rw [pow_mul,← pow_mul (scale tr N^b)]
  exact pow_le_pow_right₀ (one_le_pow₀ v) q

theorem sparse (tr : Trajectory) (i : ℕ) :
    (Dyadic tr i ↔ Exclusion tr i) ∧ (Dyadic tr i ↔ AllAbsolute tr i) := by
  obtain ⟨v,t,w,r⟩ := hierarchy tr i
  have e : Dyadic tr i ↔ Exclusion tr i :=
    ⟨fun h => (contact_iff tr i).mp h.global_bound,fun h => (r.mpr h).dyadic⟩
  exact ⟨e,e.trans (v.trans (t.trans (w.trans r))).symm⟩

#print axioms SeaDisk.Upper.dyadic
#print axioms SeaDisk.Dyadic.global_bound
#print axioms SeaDisk.sparse

end SeaDisk
end
