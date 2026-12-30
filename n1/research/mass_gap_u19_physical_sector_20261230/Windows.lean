import PhysicalSector.Positive
import LatticeDag.Xi
import LatticeDag.Selection
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! An averaged test for a common sequence of periods and cutoffs. The
witness at a given cutoff can be a different member of each finite set.
The signed numerator is summed before division. -/
noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag.Xi
namespace PhysicalSector

/-- Simultaneous recurrence for all finite initial lists of the selected
periods. Only the auxiliary choice of large sets uses an ultrafilter. -/
theorem common_rows {H : ℕ → ℕ → Prop}
    (h : ∀ m : ℕ, ∃ I : Finset ℕ, (∀ i ∈ I, m ≤ i) ∧ ∀ᶠ N in atTop, ∃ i ∈ I, H i N) :
    ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧ ∀ i N, i ≤ N → H (p i) (c N) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have many : ∃ᶠ i in atTop, ∀ᶠ N in u, H i N := by
    refine frequently_atTop.mpr fun m => ?_
    obtain ⟨I, hi, hN⟩ := h m
    obtain ⟨i, im, good⟩ := (Ultrafilter.eventually_exists_mem_iff (f := u)
      (P := H) I.finite_toSet).mp (hN.filter_mono le)
    exact ⟨i, hi _ im, good⟩
  obtain ⟨p, hp, e⟩ := extraction_of_frequently_atTop many
  have a (k : ℕ) : ∃ᶠ N in atTop, ∀ i ∈ Finset.range (k+1), H (p i) N := by
    have t : ∀ᶠ N in u, ∀ i ∈ Finset.range (k+1), H (p i) N :=
      (eventually_all_finset _).mpr fun i _ => e i
    exact t.frequently.filter_mono le
  obtain ⟨c, hc, r⟩ := extraction_forall_of_frequently a
  exact ⟨p, c, hp, hc, fun i N hi => r N i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

/-- A restriction of both index sets preserves the two different compactness
bounds, including the universal quantifier over all convergent cutoffs. -/
theorem select_sub {tr : Trajectory} {R : Renormalization tr}
    (f : LatticeDag.FixedPeriodBound R) (l : LatticeDag.LimitBound R)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    ∃ s : Selection R, ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      s.p = p ∘ q ∧ s.c = c ∘ e := by
  have fs : LatticeDag.FixedPeriodBound (R.sub p c hp hc) := by
    intro k V ρ ε hε
    filter_upwards [hp.tendsto_atTop.eventually (f k V ρ ε hε)] with i hi
    obtain ⟨C, t, b⟩ := hi
    exact ⟨C, t, hc.tendsto_atTop.eventually b⟩
  have ls : LatticeDag.LimitBound (R.sub p c hp hc) := by
    intro k V ρ ε hε
    obtain ⟨C, t, b⟩ := l k V ρ ε hε
    refine ⟨C, t, ?_⟩
    filter_upwards [hp.tendsto_atTop.eventually b] with i hi
    exact fun e he => hi (c ∘ e) (hc.comp he)
  obtain ⟨s⟩ := LatticeDag.selection_of_bounds _ fs ls
  exact ⟨⟨p ∘ s.p, c ∘ s.c, hp.comp s.hp, hc.comp s.hc, s.S, s.limit⟩,
    s.p, s.c, s.hp, s.hc, rfl, rfl⟩

variable {P : Programme} {X : Auxiliary P}

/-- The lower margin is independent of the finite set. The set is chosen
before the cutoff, and can be arbitrarily far out in the sequence of periods. -/
def PairWindows (X : Auxiliary P) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ m : ℕ, ∃ I : Finset ℕ, I.Nonempty ∧ (∀ i ∈ I, m ≤ i) ∧
    ∀ᶠ N in atTop,
      b * (∑ i ∈ I, (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re) ≤ ∑ i ∈ I, (pairInt X i N).re

/-- The lower bound only along the two sequences of the same selection. -/
def PairAt (X : Auxiliary P) (s : Selection P.R) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ (X.pair (s.p i) (s.c N) X.f X.g).re

theorem windows_of_twisted (h : TwistedPair X) : PairWindows X := by
  obtain ⟨b, pos, low⟩ := h
  refine ⟨b, pos, fun m => ?_⟩
  obtain ⟨i, hi, good⟩ := ((eventually_ge_atTop m).and low).exists
  refine ⟨{i}, Finset.singleton_nonempty _, by simpa using hi, ?_⟩
  filter_upwards [good] with N hN
  simpa only [Finset.sum_singleton] using hN.2

theorem at_of_twisted (h : TwistedPair X) (s : Selection P.R) : PairAt X s := by
  obtain ⟨b, pos, h⟩ := pairLower_of_leaves h
  exact ⟨b, pos, (s.hp.tendsto_atTop.eventually h).mono fun _ hi =>
    s.hc.tendsto_atTop.eventually hi⟩

theorem one_period (X : Auxiliary P) (i N : ℕ) (b : ℝ) :
    b ≤ (X.pair i N X.f X.g).re ↔
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ (pairInt X i N).re := by
  have vi := vacuum_real (n := X.size N) (P.tr.β i N)
  have ep : X.pair i N X.f X.g = pairInt X i N / ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) := by
    rw [show ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) =
      Magnetic.vacuum (X.size N) (P.tr.β i N) 0 from Complex.ext rfl (by simp [vi])]
    rfl
  rw [ep, Complex.div_ofReal_re, le_div_iff₀ (magnetic_positive (X.lattice N) _)]

theorem select_windows (f : LatticeDag.FixedPeriodBound P.R) (l : LatticeDag.LimitBound P.R)
    (h : PairWindows X) : ∃ s : Selection P.R, PairAt X s := by
  obtain ⟨b, pos, low⟩ := h
  have w : ∀ m : ℕ, ∃ I : Finset ℕ, (∀ i ∈ I, m ≤ i) ∧
      ∀ᶠ N in atTop, ∃ i ∈ I, b ≤ (X.pair i N X.f X.g).re := by
    intro m
    obtain ⟨I, ne, large, a⟩ := low m
    refine ⟨I, large, ?_⟩
    filter_upwards [a] with N hN
    by_contra! small
    rw [Finset.mul_sum] at hN
    exact (not_lt.mpr hN) (Finset.sum_lt_sum_of_nonempty ne fun i hi =>
      lt_of_not_ge (fun e => not_le.mpr (small i hi) ((one_period X i N b).mpr e)))
  obtain ⟨p, c, hp, hc, r⟩ := common_rows w
  obtain ⟨s, q, e, _, he, eqp, eqc⟩ := select_sub f l hp hc
  refine ⟨s, b, pos, Eventually.of_forall fun i => ?_⟩
  filter_upwards [he.tendsto_atTop.eventually_ge_atTop (q i)] with N hN
  rw [eqp, eqc]
  exact r _ _ hN

#print axioms PhysicalSector.common_rows
#print axioms PhysicalSector.select_sub
#print axioms PhysicalSector.PairWindows
#print axioms PhysicalSector.PairAt
#print axioms PhysicalSector.windows_of_twisted
#print axioms PhysicalSector.at_of_twisted
#print axioms PhysicalSector.one_period
#print axioms PhysicalSector.select_windows
end PhysicalSector
