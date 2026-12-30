import LatticeOpen.Final

/-!
# `Final` from the open leaves at gluino mass 0

A `Trajectory` may have gluino mass exactly 0 on each lattice, as in the notes and in the article [#2008]. Then one set of fields serves twice, as the fields of the
programme and as the fields of the notes at mass 0. So `MassComparisonO` compares a word with itself, and the clause `massive` of `Contact` is the clause `zero`.
-/

noncomputable section

open Filter GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.Ordered (atZero wordO)

namespace LatticeOpen

/-- **Choice, not a leaf.** The gluino mass is 0, and the fields of the programme are the fields at mass 0: the ordinary ones have the coefficients of `D.R`, the ordered ones are
`o.R0` with the scalar `o.z0`. -/
structure Massless (P : Programme) (D : BoundsSplit.Notes P.tr) (o : Ordered.Fields P) : Prop where
  mass : ∀ i N, P.tr.m i N = 0
  plain : P.R.ren = D.R.ren
  ordered : o.R = o.R0
  scalar : o.z = o.z0

/-- The trajectory at mass 0 is always allowed: `rest` below fixes the trajectory up to its mass. -/
theorem massless_massless (tr : Trajectory) : massless (massless tr) = massless tr := rfl

variable {tr : Trajectory}

theorem wordVal_atZero (hm : ∀ i N, tr.m i N = 0) (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : BoundsSplit.Word) :
    wordVal (atZero R) z i N w = wordVal R z i N w := by
  change expect (tr.β i N) 0 (wordObs R z i N w) = expect (tr.β i N) (tr.m i N) (wordObs R z i N w)
  rw [hm]

theorem wordO_atZero (hm : ∀ i N, tr.m i N = 0) (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : BoundsSplit.Word) :
    wordO (atZero R) z i N w = wordO R z i N w := by
  change expect (tr.β i N) 0 _ = expect (tr.β i N) (tr.m i N) _
  rw [hm]; rfl

/-- With the same fields on both sides the tied scalar is the scalar of the notes. -/
theorem tiedScalar_massless (hm : ∀ i N, tr.m i N = 0) {R : Renormalization tr} {D : BoundsSplit.Notes tr} (e : atZero R = D.R) (nz : ∀ i N, vac tr i N ≠ 0) :
    tiedScalar R D = D.z := by
  funext i N V f
  rw [tiedScalar, ← e, wordVal_atZero hm, wordVal_single R D.z (nz i N), sub_sub_cancel]

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- The programme on the same lattices at mass 0 with the ordinary fields of `D`. The limit theories `l` are free, no hypothesis uses them. -/
def atMassZero (D : BoundsSplit.Notes P.tr) (l : Selection (tr := massless P.tr) D.R → Mixture) : Programme := ⟨massless P.tr, D.R, l⟩

/-- **The choice can always be made**: on the same lattices, with the same `D` and the same ordered fields at mass 0. The first condition of `Renorm` then follows from the second one. -/
theorem massless_atMassZero (l) : Massless (atMassZero D l) { D with R := D.R } ⟨atZero o.R0, o.z0, atZero o.R0, o.z0⟩ ∧
    (OneMap.Covariant D.R → OneMap.Covariant (atMassZero D l).R) :=
  ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, id⟩

/-- At mass 0 the leaf `MassComparisonO` is true: both sides are the same number. -/
theorem Massless.massComparison (h : Massless P D o) : Ordered.MassComparisonO o.R o.z (o.notes D) := by
  intro 𝓥 k ρ ε _ _
  refine ⟨0, Eventually.of_forall fun i η hη => Eventually.of_forall fun N w _ => ?_⟩
  have e : wordO (o.notes D).R (o.notes D).z i N w = wordO o.R o.z i N w := by
    rw [h.ordered, h.scalar]; exact wordO_atZero h.mass o.R0 o.z0 i N w
  rw [e, sub_self, norm_zero]; exact hη.le

/-- At mass 0 the leaf `Contact` is its clause `zero`. -/
theorem Massless.contact (h : Massless P D o) (c : Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0) : Ordered.Contact D o := by
  refine ⟨?_, c⟩
  have e : atZero P.R = D.R := Ordered.atZero_eq h.plain
  obtain ⟨r, c⟩ := c.bounded
  rw [tiedScalar_massless h.mass e (LatticeMap.vacuumNonzero P), h.ordered, h.scalar]
  refine ⟨r, c.mono fun i c 𝓥 k δ M η a b d => (c 𝓥 k δ M η a b d).mono fun N c w hw => ?_⟩
  have := c w ⟨hw.len, hw.label, hw.inside, hw.norm, hw.sep⟩
  rwa [← e, wordVal_atZero h.mass, wordO_atZero h.mass] at this

theorem MasslessLeaves.open (h : MasslessLeaves P op D X n o) (m : Massless P D o) : OpenLeaves P op D X n o :=
  { h.toCommonLeaves with massComparison := m.massComparison, contact := m.contact h.contactZero }

/-- The leaves are not more than before: at any mass the leaves of `final_of_open` contain them. -/
theorem OpenLeaves.massless (h : OpenLeaves P op D X n o) : MasslessLeaves P op D X n o :=
  { h.toCommonLeaves with contactZero := h.contact.zero }

/-- **`Final` from the open leaves, for gluino mass 0.** The trajectory has gluino mass exactly 0 on each lattice, as in the notes and in the article [#2008]. Compared with `final_of_open`
the leaf `MassComparisonO` and the clause `massive` of `Contact` are gone, the other leaves are the same propositions, and `rest` has one more choice, `Massless`. A construction that keeps a
residual gluino mass uses `final_of_open`. -/
theorem final_of_massless {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : Final := by
  refine final_of_open lat hK S h0 hI form est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h.open m⟩

end LatticeOpen
