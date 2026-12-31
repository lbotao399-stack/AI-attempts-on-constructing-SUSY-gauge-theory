import SectorGap.FinitePrice

/-!
# A running test with only two insertions

The labels and six by six target are fixed before the tolerances.
The same scales work for the whole matrix. Each individual entry
may use its own cofinal sets of widths, periods and cutoffs.
-/

noncomputable section
open scoped Topology
open Filter GoT LatticeGap LatticeDag.FieldNodes

namespace SectorGap.Point

variable {tr : Trajectory} {R : Renormalization tr}

/-- The four normalizations of the two-point matrix. There is no
reflected double or estimate on a product of two readings. -/
def Two (R : Renormalization tr) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    ∃ V L, valid V L ∧ ∀ ε > 0, ∃ r s, fit r s ε ∧
      ∀ i, ∃ᶠ z in layers,
        dist (first (sample (R.sub p c hp hc) z) V i r s) (target L i) ≤ ε

def TwoStable (R : Renormalization tr) : Prop :=
  ∃ V L, valid V L ∧ ∀ ε > 0, ∃ r s, fit r s ε ∧
    ∀ i, ∀ᶠ z in layers, dist (first (sample R z) V i r s) (target L i) ≤ ε

theorem TwoStable.test (h : TwoStable R) : Two R := by
  obtain ⟨V,L,valid,h⟩ := h
  intro p c hp hc
  refine ⟨V,L,valid,fun ε hε => ?_⟩
  obtain ⟨r,s,f,t⟩ := h ε hε
  refine ⟨r,s,f,fun i => ?_⟩
  have z := t i
  unfold layers at z ⊢
  simp only [eventually_curry_iff] at z
  rw [frequently_curry_iff]
  apply Eventually.frequently
  filter_upwards [z] with b hb
  rw [frequently_curry_iff]
  apply Eventually.frequently
  filter_upwards [hp.tendsto_atTop.eventually hb] with j hj
  exact (hc.tendsto_atTop.eventually hj).frequently

structure Steps (G : Profiles.Table) extends Scales where
  rows : ∀ i, Tendsto (fun q => first G V i (r q) (s q)) atTop (𝓝 (target L i))

theorem extract_two {G : Points} {o : Ops} (u : Two R) (a : Selection R)
    (p : PointClauses a.S G o) : Nonempty (Steps (Profiles.evaluate G)) := by
  obtain ⟨V,L,valid,h⟩ := u a.p a.c a.hp a.hc
  choose r s fit small using fun q => h (Profiles.width q) (Profiles.width_pos q)
  refine ⟨⟨scales valid fit,fun i => ?_⟩⟩
  change Tendsto (fun q => first (Profiles.evaluate G) V i (r q) (s q)) atTop (𝓝 (target L i))
  have w : Tendsto Profiles.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [w.eventually_lt_const hε] with q hq
  have f : Tendsto (fun z => first (sample (R.sub a.p a.c a.hp a.hc) z) V i (r q) (s q)) layers
      (𝓝 (first (Profiles.evaluate G) V i (r q) (s q))) :=
    (sample_limit a.limit p
      (axis_order (later_time (fit q).1.1 (fit q).2.1.1 i.1)) (pair V i)).const_mul _
  exact lt_of_le_of_lt
    (le_of_tendsto_of_frequently (f.dist tendsto_const_nhds) (small q i)) hq

end SectorGap.Point

#print axioms SectorGap.Point.TwoStable.test
#print axioms SectorGap.Point.extract_two
