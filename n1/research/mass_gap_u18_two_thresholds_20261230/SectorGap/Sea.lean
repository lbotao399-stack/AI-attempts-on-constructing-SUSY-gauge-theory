import SectorGap.ZeroLift
import PositiveMass.Radius
import PositiveMass.FiniteWords

/-!
# A common interval of strictly positive masses

Apply the uniform radius theorem of #2045 at the *exact* zero-mass
map, before selecting any subsequence. The comparison at the fitted
mass is used independently. At every allowed choice inside the interval
we retain all subselections and exactly the same family of vacua.
-/

noncomputable section
open scoped Topology
open Filter GoT LatticeGap LatticeDag.BoundsSplit

namespace SectorGap

theorem Agrees.trans {t u w : Trajectory} {R : Renormalization t}
    {S : Renormalization u} {W : Renormalization w}
    (h : Agrees R S) (g : Agrees S W) : Agrees R W := by
  intro k V f hf
  filter_upwards [h k V f hf, g k V f hf] with i hi gi
  simpa only [sub_add_sub_cancel, zero_add] using hi.add gi

/-- One increment per cutoff, independent of the period. Both the
cutoff limit for each centred test list in the comparison and all
admissible choices of vacua are retained. -/
def SmallMass {P : Programme} (X : LatticeGap.Xi.Auxiliary P) : Prop :=
  ∀ cap : ℕ → ℝ, (∀ N, 0 < cap N) → ∃ ρ : ℕ → ℝ, (∀ N, 0 < ρ N ∧ ρ N < cap N) ∧
    ∀ d : ℕ → ℝ, (∀ N, 0 < d N) → (∀ N, d N ≤ ρ N) →
    ∃ (u : Trajectory) (S : Renormalization u),
      (∀ i N, u.m i N = d N) ∧ massless u = massless P.tr ∧ S.ren = (zeroRen X).ren ∧
      PositiveMass.Uniform (LatticeGap.Xi.corrA S) (LatticeGap.Xi.corrA (zeroRen X)) ∧
      Agrees P.R S ∧
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        (∀ W, LimitIs (P.R.sub p c hp hc) W ↔ LimitIs (S.sub p c hp hc) W) ∧
        (∀ v, IsLatticeLimit (P.R.sub p c hp hc) v ↔ IsLatticeLimit (S.sub p c hp hc) v)

/-- The admissible positive mass can be decreased independently
at each cutoff, without further thinning. -/
theorem mass_interval {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
    (h : Agrees P.R (zeroRen X)) : SmallMass X := by
  intro cap c
  obtain ⟨r, below, all⟩ := PositiveMass.radius (zeroRen X) c
  refine ⟨r.d, fun N => ⟨r.positive N, below N⟩, ?_⟩
  intro d pos hd
  have small : PositiveMass.admissible (massless P.tr) (fun _ => d) := by
    intro i j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (r.small i j) ?_ ?_
    · intro N
      exact mul_nonneg (div_nonneg (pos N).le (P.tr.a_pos N).le) (pow_nonneg (P.tr.β_nonneg i N) j)
    · intro N
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hd N) (P.tr.a_pos N).le)
        (pow_nonneg (P.tr.β_nonneg i N) j)
  let b : PositiveMass.Bump (massless P.tr) := ⟨d, pos, small⟩
  have same := all b hd
  have agree : Agrees (b.fields (zeroRen X)) (zeroRen X) :=
    fun k V f _ => Eventually.of_forall fun i => same.corr i k V f
  have a := h.trans agree.symm
  refine ⟨b.add, b.fields (zeroRen X), ?_, rfl, rfl, same, a, ?_⟩
  · intro i N
    exact (b.mass i N).trans (zero_add _)
  · intro p c hp hc
    have e := a.sub hp hc
    exact ⟨fun _ => ⟨e.limit, e.symm.limit⟩, e.same⟩

end SectorGap
#print axioms SectorGap.Agrees.trans
#print axioms SectorGap.mass_interval
