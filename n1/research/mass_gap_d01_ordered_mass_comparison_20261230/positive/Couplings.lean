import PositiveMass.Subsequence

/-! Keep the entire inverse-coupling family, the same interval and almost-everywhere qualification. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ}
open MeasureTheory

def modifyFamily (fam : CouplingFamily) (e : ∀ x, Bump (fam.tr x)) : CouplingFamily :=
  { fam with tr := fun x => (e x).add }

theorem family_positive (fam : CouplingFamily) (C : ℝ → ℕ → ℝ) (h : ∀ x N, 0 < C x N) :
    ∃ g : CouplingFamily, g.lo = fam.lo ∧ g.hi = fam.hi ∧
      ∀ x, massless (g.tr x) = massless (fam.tr x) ∧ Strict (g.tr x) ∧
        (∃ d : ℕ → ℝ, (∀ N, 0 < d N ∧ d N < C x N) ∧
          ∀ i N, (g.tr x).m i N = (fam.tr x).m i N + d N) ∧
        (succeeds (fam.tr x) → succeeds (g.tr x)) := by
  choose e he hs using fun x => before_selection (fam.tr x) (h x)
  exact ⟨modifyFamily fam e,rfl,rfl,fun x => ⟨(e x).erase,(e x).pos,
    ⟨(e x).d,fun N => ⟨(e x).positive N,he x N⟩,(e x).mass⟩,hs x⟩⟩

def StrictAE : Prop :=
  ∃ fam : CouplingFamily, (∀ x, Strict (fam.tr x)) ∧
    ∀ᵐ x ∂volume.restrict (Set.Icc fam.lo fam.hi), succeeds (fam.tr x)

theorem strict_ae : LatticeGap.FinalAE ↔ StrictAE := by
  constructor
  · rintro ⟨fam,h⟩
    obtain ⟨g,hl,hh,hg⟩ := family_positive fam (fun _ _ => 1) (fun _ _ => zero_lt_one)
    refine ⟨g,fun x => (hg x).2.1,?_⟩
    rw [hl,hh]
    exact h.mono fun x hx => (hg x).2.2.2 hx
  · rintro ⟨fam,_,h⟩
    exact ⟨fam,h⟩

#print axioms PositiveMass.modifyFamily
#print axioms PositiveMass.family_positive
#print axioms PositiveMass.StrictAE
#print axioms PositiveMass.strict_ae

end PositiveMass
end
