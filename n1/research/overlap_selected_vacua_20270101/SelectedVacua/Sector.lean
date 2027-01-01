import SelectedVacua.Outcome

/-! Adapted from MagneticVacuum.Sector.existence_at. Keep the input subsequences, every empty-word identity and the common value in the ring before passing to the fibres. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open MagneticVacuum Complex XuGap.ActualFiniteSU2OverlapU01

theorem at_selection (P : Programme)
    (s : Selection P.R) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u02 : P.VacuumNonzero)
    (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality) (lor : P.LorentzRestored)
    (susy : P.Supercharges) (mult : P.CurrentMultiplet) (anom : P.AnomalyNonzero)
    (stress : P.StressTranslates) (curl : P.Curl) (rotc : P.RotationsOnCohomology)
    (exp : P.Expansion) (ring : P.Ring) (xi : NonzeroAt P s) (all : P.FieldsInSectors)
    : Resolved s := by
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
  obtain ⟨S, ξ, hS⟩ := ring s (e0 s)
  have hn := xi (e0 s) S ξ hS
  suffices lim : IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
      ∀ᵐ a ∂v.μ, SYM (v.T a) ∧ NoNumber (v.T a) ∧ MeasuredSquare (v.T a) ξ from
    ⟨v,ξ,⟨lim.1,hn,lim.2⟩,recorded s lim.1⟩
  constructor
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
  · have h3 : ∀ᵐ a ∂D.μ, ∀ n m, Nonempty ((D.F a).theory.ShortDistance n m) := by
      rw [ae_all_iff]; intro n
      rw [ae_all_iff]; intro m
      obtain ⟨S₀⟩ := exp s (e0 s) n m
      exact (c3 _ hl.spaces hl.rotations ho D hD n m S₀).mono fun a ⟨S', _⟩ => ⟨S'⟩
    filter_upwards [hD.operators, hD.unique, all s (e0 s) D hD, h3,
      c3 _ hl.spaces hl.rotations ho D hD 6 6 S] with a hoa hua hfa hea ⟨S', hc, hd⟩
    have hr := hS.sector (D.F a) S' hc hd
    have hla := hl.sector (D.F a)
    exact ⟨sym_of_clauses hla hoa hua hfa.2 hea ⟨S', hr.relation⟩
      (valueSquared _ hla hoa hua S' ξ hr hn), hfa.1,square hla hoa hua S' hr⟩

end SelectedVacua

#print axioms SelectedVacua.at_selection
