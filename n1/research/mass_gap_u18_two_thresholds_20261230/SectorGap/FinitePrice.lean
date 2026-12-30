import SectorGap.PointTests
import LatticeDag.Split.Charges.List
import SectorGap.RealAxis

/-!
# A real inequality involving only finite regulator integrals

Test the same V and L through all precisions. Each test fixes the
two distances and reflection height before the smearing width, period
and cutoff. At a given width, period and cutoff, every term is an
ordinary normalized, ordered, centered lattice integral.

Regulator permits thinning and frequently-small values. Stable is a
simpler sufficient estimate with neither feature.
-/

noncomputable section
open scoped Topology InnerProductSpace
open Filter GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

abbrev Stage := ℕ × ℕ × ℕ

/-- Outer to inner: width index, period index, cutoff index. -/
def layers : Filter Stage := atTop.curry (atTop.curry atTop)

variable {tr : Trajectory}

def sample (R : Renormalization tr) (z : Stage) : Profiles.Table :=
  fun _ x V => R.corr z.2.1 z.2.2 V (Profiles.test z.1 ∘ x)

def fit (r s ε : ℝ) : Prop :=
  (0 < r ∧ r < 1) ∧ (0 < s ∧ s < 1) ∧ r ≤ ε ∧ s ≤ ε ∧
  dist (Real.log (1 / r) / Real.log (1 / s)) (1 / 2) ≤ ε

def valid (V : Fin 6 → Label) (L : Six) : Prop :=
  (∀ a, V a ∈ Label.dim 6) ∧ L.det ≠ 0 ∧ ∀ b, twoFour b * L = L * twoFour b

/-- One mixed inequality on finite lattice words. The choices of
periods and cutoffs are independent of the word. No assertion of
convergence is part of this hypothesis. -/
def Regulator (R : Renormalization tr) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    ∃ V L, valid V L ∧ ∀ ε > 0, ∃ r s t, fit r s ε ∧
      ∃ᶠ z in layers, price (sample (R.sub p c hp hc) z) NameList.ρ V L r s t ≤ ε

def Stable (R : Renormalization tr) : Prop :=
  ∃ V L, valid V L ∧ ∀ ε > 0, ∃ r s t, fit r s ε ∧
    ∀ᶠ z in layers, price (sample R z) NameList.ρ V L r s t ≤ ε

theorem Stable.test {R : Renormalization tr} (a : Stable R) : Regulator R := by
  obtain ⟨V,L,h,g⟩ := a
  intro p c hp hc
  refine ⟨V,L,h,fun ε he => ?_⟩
  obtain ⟨r,s,t,f,z⟩ := g ε he
  refine ⟨r,s,t,f,?_⟩
  unfold layers at z ⊢
  simp only [eventually_curry_iff] at z
  rw [frequently_curry_iff]
  apply Eventually.frequently
  filter_upwards [z] with b hb
  rw [frequently_curry_iff]
  apply Eventually.frequently
  filter_upwards [hp.tendsto_atTop.eventually hb] with i hi
  exact (hc.tendsto_atTop.eventually hi).frequently

variable {R : Renormalization tr} {S : Schwinger} {G : Points} {o : Ops}

theorem sample_limit (l : LimitIs R S) (p : PointClauses S G o)
    {k : ℕ} {x : Fin k → E4} (h : ∀ i j, i < j → x i 0 < x j 0) (V : Fin k → Label) :
    Tendsto (fun z => sample R z k x V) layers (𝓝 (G k x V)) := by
  obtain ⟨box,e⟩ := l
  refine successive ?_ (Profiles.value p h V)
  filter_upwards [Profiles.time h] with b hb
  obtain ⟨hi,ho⟩ := e k V _ hb
  exact successive hi ho

theorem price_limit (l : LimitIs R S) (p : PointClauses S G o)
    (V : Fin 6 → Label) (L : Six) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℕ) :
    Tendsto (fun z => price (sample R z) NameList.ρ V L r s t) layers
      (𝓝 (price (Profiles.evaluate G) NameList.ρ V L r s t)) := by
  unfold price
  refine tendsto_finset_sum Finset.univ fun i _ => ?_
  have f : Tendsto (fun z => first (sample R z) V i r s) layers
      (𝓝 (first (Profiles.evaluate G) V i r s)) :=
    (sample_limit l p (axis_order (later_time hr hs i.1)) (pair V i)).const_mul _
  have g := sample_limit l p (mirror_order (later_time hr hs i.1) (time_pos hr hs i.1 t))
    (twice NameList.ρ (pair V i))
  have h : Tendsto (fun z => second (sample R z) NameList.ρ V i r s t) layers
      (𝓝 (second (Profiles.evaluate G) NameList.ρ V i r s t)) :=
    ((Complex.continuous_re.tendsto _).comp g).const_mul _
  exact (tendsto_const_nhds.sub ((tendsto_const_nhds.inner f).const_mul (2 : ℝ))).add h

def scales {V : Fin 6 → Label} {L : Six} {r s : ℕ → ℝ}
    (h : valid V L) (fit : ∀ q, fit (r q) (s q) (Profiles.width q)) : Scales := by
  have w : Tendsto Profiles.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨V,h.1,r,s,fun q => (fit q).1,fun q => (fit q).2.1,?_,?_,?_,L,h.2.1,h.2.2⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
      (fun q => (fit q).1.1.le) (fun q => (fit q).2.2.1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
      (fun q => (fit q).2.1.1.le) (fun q => (fit q).2.2.2.1)
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [w.eventually_lt_const hε] with q hq
    exact lt_of_le_of_lt (fit q).2.2.2.2 hq

/-- At ordered points the fixed-width estimates pass to the cutoff
and then period limit. The order of these limits is encoded in layers. -/
theorem extract (u : Regulator R) (a : Selection R) (p : PointClauses a.S G o)
    (e : o.star = NameList.ρ) : Nonempty (Tests (Profiles.evaluate G) o.star) := by
  obtain ⟨V,L,valid,h⟩ := u a.p a.c a.hp a.hc
  choose r s t fit small using fun q => h (Profiles.width q) (Profiles.width_pos q)
  refine ⟨⟨scales valid fit,t,?_⟩⟩
  · intro q
    rw [e]
    exact le_of_tendsto_of_frequently
      (price_limit a.limit p V L (fit q).1.1 (fit q).2.1.1 (t q)) (small q)

end SectorGap.Point

#print axioms SectorGap.Point.Stable.test
#print axioms SectorGap.Point.sample_limit
#print axioms SectorGap.Point.price_limit
#print axioms SectorGap.Point.extract
