import ExactContacts.Estimates
import SelectedVacua.Stages
import SelectedVacua.Persistence
import SelectedVacua.Final

/-!
# All limits of the fixed coefficients

Comparison is made after the choice of classical representatives and
the chiral average. Only the finite winding restriction is removed.
No estimates are transferred from an arbitrary raw representative.
-/

noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.OneMap
open LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeDag.NameList
open LatticeDag.BoundsSplit LatticeOpen Recon.Quarter NativeDelay SelectedVacua
namespace ExactContacts

variable {tr : Trajectory}

theorem Box.common (b : Box tr) (R : Renormalization tr) :
    Alphabet (ordinary (b.rows R)) (ordinary (chosen R)) := by
  apply Common.alphabet
  refine Eventually.of_forall fun i V => ?_
  obtain ⟨d,e⟩ := exists_dim V
  exact (b.rows_same R d i).mono fun _ h => (h V e).2

namespace Seed
variable (s : Seed tr)

def unrestricted := ordinary (chosen s.source)

theorem coefficients : Alphabet (ordinary s.ordered) s.unrestricted :=
  s.small.common s.source

theorem same_vacua (t : Selection (ordinary s.ordered)) (v : Vacua) (ξ : ℂ) :
    Constructed ((ordinary s.ordered).sub t.p t.c t.hp t.hc) v ξ ↔
      Constructed (s.unrestricted.sub t.p t.c t.hp t.hc) v ξ := by
  have a := NativeWindow.on_sub s.coefficients t.hp t.hc
  exact ⟨fun h => ⟨a.transfer h.1,h.2⟩,fun h => ⟨(NativeWindow.reverse a).transfer h.1,h.2⟩⟩

end Seed

/-- All notation and estimates use the very same fields. The input
`limit` is the placeholder required by the original programme type.
The actual vacuum realization is obtained by reconstruction. -/
structure Setting (s : Seed tr) where
  limit : Selection (ordinary s.ordered) → Mixture
  tests : Profiles s.small
  r : ℕ
  op : Selection (s.programme limit).R → Moves
  names : Names
  list : ListConditions names
  current : QuarterCurrent names
  estimates : Estimates (s.programme limit) op (s.notes r) (s.auxiliary limit tests) names
    (s.fields limit r)

namespace Setting
variable {s : Seed tr} (a : Setting s)

def comparison := Ordered.MassComparisonO (s.fields a.limit a.r).R
  (s.fields a.limit a.r).z ((s.fields a.limit a.r).notes (s.notes a.r))

theorem family_zero {j k : ℕ} (e : ExplicitLattice tr j k) (h : tr.Massless)
    (c : Energy.Choice tr) : Family (s.auxiliary a.limit a.tests) :=
  on_massless_stage (s.stage_zero a.limit a.tests a.r a.estimates)
    (s.massless_fields a.limit a.r h) (e.grid (s.spacing a.r))
    (s.laws a.limit a.tests a.r e) c a.list ⟨s.plane_law a.limit,a.current⟩

theorem family_open {j k : ℕ} (e : ExplicitLattice tr j k) (m : a.comparison)
    (c : Energy.Choice tr) : Family (s.auxiliary a.limit a.tests) :=
  on_stage (s.stage_open a.limit a.tests a.r a.estimates m)
    (e.grid (s.spacing a.r)) (s.laws a.limit a.tests a.r e) c a.list
    ⟨s.plane_law a.limit,a.current⟩

theorem joint (f : Family (s.auxiliary a.limit a.tests)) :
    ∃ (t : Selection (ordinary s.ordered)) (v : Vacua) (ξ : ℂ),
      MagneticVacuum.Detect (s.auxiliary a.limit a.tests) t.p t.c ∧
      Readout t.S v ∧ Constructed ((ordinary s.ordered).sub t.p t.c t.hp t.hc) v ξ ∧
      Constructed (s.unrestricted.sub t.p t.c t.hp t.hc) v ξ ∧
      ∀ᵐ i ∂v.μ, Good (v.T i) ∧ MeasuredSquare (v.T i) ξ := by
  obtain ⟨t,d,_⟩ := f.stable
  obtain ⟨v,ξ,h,u⟩ := f.realize t d
  exact ⟨t,v,ξ,d,u,h,(s.same_vacua t v ξ).mp h,h.good⟩

end Setting
end ExactContacts
