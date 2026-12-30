import PhysicalSector.Windows
import LatticeDag.PlusName
import LatticeDag.Xi
import LatticeDag.XiPair

/-! Keep the value of the twisted insertion through the two subsequences.
Compare LatticeDag.Xi.xi_of_lower, which only needs a contradiction at zero. -/

noncomputable section
open MeasureTheory Filter GoT LatticeGap LatticeGap.Xi LatticeDag.Xi
open scoped Topology
namespace PhysicalSector

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R}

theorem re_floor {w : ℕ → ℕ → ℂ} {z : ℂ} {c : ℝ}
    (sm : Tiny fun i N => w i N - z)
    (lb : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (w i N).re) : c ≤ z.re := by
  by_contra! lt
  obtain ⟨i, hi, li⟩ := ((sm _ (sub_pos.mpr lt)).and lb).exists
  obtain ⟨N, hn, ln⟩ := (hi.and li).exists
  exact (not_lt_of_ge ln) (by
    have h := (Complex.re_le_norm (w i N - z)).trans_lt hn
    rw [Complex.sub_re] at h
    linarith)

/-- The coefficient z is the normalization of the plus field in the
untwisted theory. Neither smearing integral is set to one. -/
def PositivePair (X : Auxiliary P) (s : Selection P.R) (ξ : ℂ) : Prop :=
  ∃ (q e : ℕ → ℕ) (z : ℂ) (V : Label) (c : ℝ),
    StrictMono q ∧ StrictMono e ∧ z ≠ 0 ∧ (P.limit s).read V = z • (P.limit s).T.φ ∧
    PlusExact X V ∧ 0 < c ∧
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (X.pair (s.p i) (s.c N) X.f X.g).re) ∧
    (let w := z^2 * ξ * (∫ x, X.f x) * ∫ x, X.g x
     c ≤ w.re ∧ Tiny fun i N => X.pair (s.p (q i)) (s.c (e N)) X.f X.g - w)

theorem positive_pair (s : Selection P.R) (e0 : EnergyZero (P.limit s).T)
    (hl : LabelClauses (P.limit s).T) (ho : Operators (P.limit s).T)
    (tie : P.Tie) (pair : PairAt X s) (perLim : PeriodicFunctionalTiny X)
    (transfer : AuxiliaryTransfer)
    (plus : ∃ V, PlusExact X V ∧ ∀ t : Selection P.R, EnergyZero (P.limit t).T →
      ∃ z : ℂ, (P.limit t).read V = z • (P.limit t).T.φ)
    (sym : EuclideanSymmetry P)
    {S : (P.limit s).T.ShortDistance 6 6} {ξ : ℂ} (ring : RingAt (P.limit s).T S ξ) :
    PositivePair X s ξ := by
  obtain ⟨q, e, ω, ν, r, hq, he, hω, hν, rules, per, r0, rlim, common⟩ := perLim s e0
  obtain ⟨ch, hch⟩ := sym s e0
  have vac := hch q e ω hq he hω
  have a := LatticeDag.Xi.Pair.twoPointIsXi _ hl ho ω (euclideanOf tie s hq he hω)
    vac.centered S ξ ring
  have b := transfer _ hl ho ω ν ch X.d r X.d_pos r0 rlim vac rules per common ξ a X.f X.g X.sep
  obtain ⟨V, hA, all⟩ := plus
  obtain ⟨z, hV⟩ := all s e0
  let w := z^2 * ξ * (∫ x, X.f x) * ∫ x, X.g x
  have value : ν [((P.limit s).read V, X.f), ((P.limit s).read V, X.g)] = w := by
    rw [hV]
    have s1 := rules.smul [] [(z • (P.limit s).T.φ, X.g)] (P.limit s).T.φ z X.f X.sep
    have s2 := rules.smul [((P.limit s).T.φ, X.f)] [] (P.limit s).T.φ z X.g X.sep
    simp only [List.nil_append, List.singleton_append] at s1 s2
    rw [s1, s2, b]
    unfold w
    ring
  have sm := tiny_of_iterLim (hν [(V, X.f), (V, X.g)] X.sep)
  simp only [List.map_cons, List.map_nil, value, ← pair_of_exact hA] at sm
  obtain ⟨c, hc, low⟩ := pair
  have hw : c ≤ w.re := by
    apply re_floor sm
    filter_upwards [hq.tendsto_atTop.eventually low] with i hi
    exact he.tendsto_atTop.eventually hi
  have hz : z ≠ 0 := by
    intro e
    exact (not_le_of_gt hc) (by simpa [w, e] using hw)
  exact ⟨q, e, z, V, c, hq, he, hz, hV, hA, hc, low, hw, sm⟩

theorem pair_ne {ξ : ℂ} (h : PositivePair X s ξ) : ξ ≠ 0 := by
  obtain ⟨_, _, z, _, c, _, _, _, _, _, pos, _, bound, _⟩ := h
  rintro rfl
  exact (not_le_of_gt pos) (by simpa using bound)

#print axioms PhysicalSector.re_floor
#print axioms PhysicalSector.PositivePair
#print axioms PhysicalSector.positive_pair
#print axioms PhysicalSector.pair_ne
end PhysicalSector
