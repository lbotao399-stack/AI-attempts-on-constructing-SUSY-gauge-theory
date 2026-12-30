import LatticeDag.Split.Root

/-!
# The gluino mass is chosen after the cutoffs

The hypothesis `rest` of `final_of_family`, `final_of_core`, `final_of_small` and `final_of_lattices` fixes the trajectory of the programme up to its gluino mass. Before,
it fixed the mass too. Here: the old form implies the new one, for any further conditions `A` on the programme, so nothing is lost; and every admissible mass is allowed.
-/

open LatticeGap LatticeDag.BoundsSplit

namespace LatticeDag.FreeMass

/-- **The old hypothesis implies the new one**, for one trajectory `tr` of the family. -/
theorem of_equal {tr : Trajectory} {A : Programme → Prop}
    (old : ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), P.tr = tr.sub p' c' hp' hc' ∧ A P) :
    ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (tr.sub p' c' hp' hc') ∧ A P :=
  let ⟨P, p', c', hp', hc', e, a⟩ := old
  ⟨P, p', c', hp', hc', congrArg massless e, a⟩

/-- **The hypothesis `rest` of `final_of_lattices` before the change implies the present one.** `A` stands for the clauses about the fields and names. -/
example {fam : CouplingFamily} {I : Set ℝ} {Q : ℕ → ℝ → Prop} {w : ℝ → ℕ → ℕ → ℝ} {A : Programme → Prop}
    (old : ∀ δ ∈ I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), P.tr = ((fam.tr δ).sub p c hp hc).sub p' c' hp' hc' ∧ A P) :
    ∀ δ ∈ I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧ A P :=
  fun δ h q p c hp hc ch lo => of_equal (old δ h q p c hp hc ch lo)

/-- The trajectory `tr` with another admissible mass. -/
def withMass (tr : Trajectory) (m : ℕ → ℕ → ℝ) (h0 : ∀ i N, 0 ≤ m i N)
    (hl : ∀ i K, Filter.Tendsto (fun N => m i N / tr.a N * tr.β i N ^ K) Filter.atTop (nhds 0)) : Trajectory :=
  { tr with m := m, m_nonneg := h0, m_lim := hl }

/-- **Every admissible mass is allowed.** -/
example (tr : Trajectory) (m h0 hl) : massless (withMass tr m h0 hl) = massless tr := rfl

/-- The bound of the vacuum does not see the mass either. -/
example (tr : Trajectory) (m h0 hl) (u : ℕ → ℕ → ℝ) (h : VacuumLower (tr := tr) u) : VacuumLower (tr := withMass tr m h0 hl) u := h

end LatticeDag.FreeMass

#print axioms LatticeDag.FreeMass.of_equal
