import LatticeGap.Nodes
import LatticeGap.ValueSquared

/-!
# The nodes imply the target
-/

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeGap

/-- The Berezin integral of the empty word is the Pfaffian. -/
theorem berezin_one {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : berezin U m 1 = vacuum U m := by
  have h : (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) 1 =
      Finsupp.single (1 : FreeMonoid (Slot n)) (1 : ℂ) := by
    rw [map_one]; rfl
  rw [berezin, LinearMap.comp_apply]
  erw [h, Finsupp.linearCombination_single]
  rw [one_smul, ← fieldWord_empty]
  congr 1
  funext j
  exact Fin.elim0 j

theorem integral_empty (g : (Fin 0 → E4) → ℂ) : ∫ x, g x = g 0 := by
  have h : (volume : Measure (Fin 0 → E4)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]; simp
  rw [integral_unique, measureReal_def, h, ENNReal.toReal_one, one_smul]
  congr 1
  funext j
  exact j.elim0

/-- On a lattice with nonzero vacuum integral the correlation function of no fields is one. -/
theorem corr_zero {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    (h : denominator (n := tr.size i N) (tr.β i N) (tr.m i N) ≠ 0)
    (V : Fin 0 → Label) (f : Fin 0 → Test) : R.corr i N V f = 1 := by
  simp only [Renormalization.corr, List.ofFn_zero, List.prod_nil, expect, berezin_one]
  exact div_self h

/-- A property of almost every pure sector of every limit theory. -/
def Programme.AlmostEverySector (P : Programme) (p : Theory → Prop) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D →
    ∀ᵐ a ∂D.μ, p (D.F a).theory

/-- The limit theory of one selection, split into sectors, is a lattice limit. `p` is any further
property which almost every sector has; it is `Nonfree` in `finalNonfree_of_nodes`. Only one convergent selection is
needed, so weaker bounds than `UniformBounds` can be used. -/
theorem existence_with (P : Programme) (p : Theory → Prop)
    (sel : Nonempty (Selection P.R)) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u02 : P.VacuumNonzero)
    (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors)
    (extra : P.AlmostEverySector p) :
    ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
      ∀ᵐ l ∂v.μ, (SYM (v.T l) ∧ NoNumber (v.T l)) ∧ p (v.T l) := by
  obtain ⟨s⟩ := sel
  have hl : LabelClauses (P.limit s).T :=
    ⟨(fields s).1, (lor s (e0 s)).1, (susy s (e0 s)).1, mult s (e0 s), anom s (e0 s),
      curl s (e0 s), rotc s (e0 s)⟩
  have ho : Operators (P.limit s).T :=
    ⟨(fields s).2, loc s (e0 s), (lor s (e0 s)).2, (susy s (e0 s)).2, stress s (e0 s)⟩
  obtain ⟨D, hD⟩ := c2 _ hl.spaces hl.rotations hl.charges ho
  obtain ⟨G, hG, hGm⟩ := c4 _ hl.spaces ho D hD
  let v : Vacua :=
    { Λ := D.Λ
      μ := D.μ
      prob := D.prob
      T := fun a => (D.F a).theory
      read := fun _ => (P.limit s).read
      W := fun a k V => G a k fun j => (P.limit s).read (V j) }
  haveI := D.prob
  refine ⟨P.tr.sub s.p s.c s.hp s.hc, P.R.sub s.p s.c s.hp s.hc, v, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨box, hbox⟩ := s.limit
      refine ⟨box, fun k V f hf => ?_⟩
      obtain ⟨h1, h2⟩ := hbox k V f hf
      obtain ⟨g1, g2⟩ := hGm k _ _ (tie.continues s k V) f hf
      refine ⟨h1, g1, ?_⟩
      have key : s.S k V f = ∫ x : Fin k → E4, (P.limit s).W k V (euclid x) * ∏ j, f j (x j) := by
        cases k with
        | succ k => exact tie.euclidean s k V f hf
        | zero =>
          have e1 : s.S 0 V f = 1 := by
            have b : ∀ᶠ i in atTop, box i 0 V f = 1 := h1.mono fun i hi =>
              tendsto_nhds_unique hi (tendsto_const_nhds.congr fun N =>
                (corr_zero _ i N (u02 (s.p i) (s.c N)) V f).symm)
            exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (b.mono fun i hi => hi.symm))
          have e2 : (P.limit s).W 0 V (euclid 0) = 1 := by
            have c := (tie.continues s 0 V).2 f fun j => j.elim0
            have n1 := ho.fields.vacuum_norm
            simp only [List.ofFn_zero, List.prod_nil, Module.End.one_apply, Finset.univ_eq_empty,
              Finset.prod_empty, mul_one, inner_self_eq_norm_sq_to_K, n1] at c
            have d : ∀ ε : ℝ, (∫ x : Fin 0 → E4, (P.limit s).W 0 V
                (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0)) =
                (P.limit s).W 0 V (euclid 0) := by
              intro ε
              rw [integral_empty]
              congr 1
              funext j
              exact j.elim0
            simp only [d] at c
            have := tendsto_nhds_unique c tendsto_const_nhds
            simpa using this.symm
          rw [e1, integral_empty]
          rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, e2]
      rw [key, ← g2] at h2
      exact h2
    · exact hG.mono fun a h k V => h k _
    · exact Eventually.of_forall fun a => tie.onto s
    · exact Eventually.of_forall fun a => tie.dim s
    · choose σ hσ using fun V => tie.onto s ((P.limit s).T.star ((P.limit s).read V))
      exact ⟨σ, Eventually.of_forall fun a V => (hσ V).symm⟩
    · exact fun V => hD.bounded ((P.limit s).read V)
    · exact Eventually.of_forall fun a => null s
  · obtain ⟨S, ξ, hS⟩ := ring s (e0 s)
    have h3 : ∀ᵐ a ∂D.μ, ∀ n m, Nonempty ((D.F a).theory.ShortDistance n m) := by
      rw [ae_all_iff]; intro n
      rw [ae_all_iff]; intro m
      obtain ⟨S₀⟩ := exp s (e0 s) n m
      exact (c3 _ hl.spaces hl.rotations ho D hD n m S₀).mono fun a ⟨S', _⟩ => ⟨S'⟩
    filter_upwards [extra s (e0 s) D hD, hD.operators, hD.unique, all s (e0 s) D hD, h3,
      c3 _ hl.spaces hl.rotations ho D hD 6 6 S] with a hpa hoa hua hfa hea ⟨S', hc, hd⟩
    have hr := hS.sector (D.F a) S' hc hd
    have hla := hl.sector (D.F a)
    exact ⟨⟨sym_of_clauses hla hoa hua hfa.2 hea ⟨S', hr.relation⟩
      (valueSquared _ hla hoa hua S' ξ hr (xi s (e0 s) S ξ hS)), hfa.1⟩, hpa⟩

theorem existence_of_nodes (P : Programme)
    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds)
    (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors) :
    Existence := by
  obtain ⟨tr, R, v, hv, h⟩ := existence_with P (fun _ => True) (c1 P.tr P.R u04) c2 c3 c4 u02 tie null fields e0 loc lor susy mult
    anom stress curl rotc exp ring xi all
    fun _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial
  exact ⟨tr, R, v, hv, h.mono fun _ h => h.1⟩

/-- The proposed target from the nodes, by `GoT.gapOfTheory`. -/
theorem final_of_nodes (P : Programme)
    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds)
    (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
    (exp : P.Expansion) (ring : P.Ring) (xi : P.XiNonzero) (all : P.FieldsInSectors) : Final :=
  final_of_existence (existence_of_nodes P c1 c2 c3 c4 u02 u04 tie null fields e0 loc lor susy mult
    anom stress curl rotc exp ring xi all)

end LatticeGap

#print axioms LatticeGap.final_of_nodes
