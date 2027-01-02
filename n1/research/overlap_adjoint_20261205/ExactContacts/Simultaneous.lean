import ExactContacts.Installation

/-!
# Both derivative commutations and all vacuum conclusions on one choice
-/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace ExactContacts
open LatticeDag.Compact GoT.Theory LatticeDag.ChargeWitness MagneticVacuum
open IndexRoot NativeStages

open SelectedVacua


namespace Seed
variable {tr : Trajectory} (s : Seed tr)
  (l : Selection (ordinary s.derived.ordered) → Mixture)
  (o : Selection (s.derived.programme l).R → Moves)
  (p : Profiles s.small) (r : ℕ) (j : Currents)


variable (h : s.asks l o p r j)

theorem genuine :
    (s.setting l o p r j h).names.J = LatticeSymm.current j.s j.t ∧
    (s.setting l o p r j h).names.φ = j.c • plusLabel ∧
    (∀ α, TotalJets.Intertwines ((s.setting l o p r j h).names.δ α) ∧
      TotalJets.Intertwines ((s.setting l o p r j h).names.δb α)) ∧
    (∀ b, (opsOf (s.setting l o p r j h).op b).der = TotalJets.D) :=
  ⟨rfl,rfl,j.commutes (s.regular_fields l r) h.wardBeside,fun _ => rfl⟩

theorem family {u k : ℕ} (lat : ExplicitLattice tr u k) (c : Energy.Choice tr)
    (m : tr.Massless ∨ (s.setting l o p r j h).comparison) :
    SelectedVacua.Family (s.derived.auxiliary l p) := by
  rcases m with m|m
  · exact (s.setting l o p r j h).family_zero lat m c
  exact (s.setting l o p r j h).family_open lat m c

theorem joint {u k : ℕ} (lat : ExplicitLattice tr u k) (c : Energy.Choice tr)
    (m : tr.Massless ∨ (s.setting l o p r j h).comparison) :
    ∃ (t : Selection (ordinary s.derived.ordered)) (v : Vacua) (ξ : ℂ),
      MagneticVacuum.Detect (s.derived.auxiliary l p) t.p t.c ∧
      Readout t.S v ∧ Constructed ((ordinary s.derived.ordered).sub t.p t.c t.hp t.hc) v ξ ∧
      Constructed (s.derived.unrestricted.sub t.p t.c t.hp t.hc) v ξ ∧
      ∀ᵐ i ∂v.μ, Good (v.T i) ∧ MeasuredSquare (v.T i) ξ :=
  (s.setting l o p r j h).joint (s.family l o p r j h lat c m)


end Seed

end ExactContacts
