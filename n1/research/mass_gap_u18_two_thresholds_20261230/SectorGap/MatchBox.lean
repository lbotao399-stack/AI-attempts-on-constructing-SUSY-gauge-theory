import SectorGap.PairEstimate
import SectorGap.GridEnergy

/-!
# Using the family subtraction on the actual magnetic box

The period of the auxiliary box is fixed. Its coupling is taken from
each large A box. Even when the spacings coincide, the fixed small box
at the original family parameter need not have this bare coupling.
We price it at the unique family parameter with the same bare coupling.
All comparisons are made before taking ratios or selecting sectors.
-/

noncomputable section
open GoT Set Filter LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Energy
open scoped Topology
namespace SectorGap

/-- The two nested cofinal choices may depend on the coupling. -/
def Fitted (fam : CouplingFamily) (a : ℝ)
    (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) (P : Programme) : Prop :=
  ∃ (q e : ℕ → ℕ) (hq : StrictMono q) (he : StrictMono e),
    BoundsSplit.massless P.tr = BoundsSplit.massless (((fam.tr a).sub p c hp hc).sub q e hq he)

namespace MatchBox

variable {fam : CouplingFamily} {P : Programme} {X : Auxiliary P}
    {p c k : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c} {a : ℝ}
    {j l K r : ℕ} {S : Disk fam} {C : ℝ} {W : ℕ → ℕ → ℂ → ℂ}

structure Track (fam : CouplingFamily) (a : ℝ) (P : Programme) (d k : ℕ → ℕ) : Prop where
  spacing : ∀ N, P.tr.a N = (fam.tr fam.lo).a (k N)
  bare : ∀ i N, P.tr.β i N = (fam.tr a).β (d i) (k N)

theorem track (h : Fitted fam a p c hp hc P) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ Track fam a P (p ∘ q) (c ∘ e) := by
  obtain ⟨q,e,hq,he,t⟩ := h
  refine ⟨q,e,hq,he,?_,?_⟩
  · intro N
    rw [fam.a_common fam.lo a]
    exact congrArg (fun tr : Trajectory => tr.a N) t
  · intro i N
    exact congrArg (fun tr : Trajectory => tr.β i N) t

def Bracket (fam : CouplingFamily) (P : Programme) (r : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    P.tr.β i N ∈ Icc ((fam.tr fam.lo).β r (k N)) ((fam.tr fam.hi).β r (k N))

/-- This sufficient condition needs only fixed-period convergence.
The one-loop slope alone does not provide it. -/
theorem bracket_of_limit {d : ℕ → ℕ} (t : Track fam a P d k)
    (ha : a ∈ Ioo fam.lo fam.hi)
    (b : ∀ᶠ i in atTop, Tendsto
      (fun N => (fam.tr a).β (d i) (k N) - (fam.tr a).β r (k N)) atTop (𝓝 0)) :
    Bracket fam P r k := by
  obtain ⟨u,hu,_,f⟩ := fam.rate
  have lo : -(u * (a-fam.lo)) < 0 := neg_neg_of_pos (mul_pos hu (sub_pos.mpr ha.1))
  have hi : 0 < u * (fam.hi-a) := mul_pos hu (sub_pos.mpr ha.2)
  filter_upwards [b] with i h
  filter_upwards [h.eventually (Ioo_mem_nhds lo hi)] with N e
  rw [t.bare]
  have hx : a ∈ fam.I := Ioo_subset_Icc_self ha
  constructor
  · have l₀ := (f r (k N) fam.lo (left_mem_Icc.mpr fam.lt.le) a hx ha.1.le).1
    linarith [e.1]
  · have l₁ := (f r (k N) a hx fam.hi (right_mem_Icc.mpr fam.lt.le) ha.2.le).1
    linarith [e.2]

/-- Exact identification in the auxiliary box, including the original
partition integral, and uniqueness of the evaluation point. -/
def Identifies (X : Auxiliary P) (fam : CouplingFamily) (r : ℕ) (k : ℕ → ℕ)
    (y : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    y i N ∈ fam.I ∧ X.size N = (fam.tr (y i N)).size r (k N) ∧
    (fam.tr (y i N)).β r (k N) = P.tr.β i N ∧
    partition X i N = ZP fam (y i N) r (k N) ∧
    ∀ z ∈ fam.I, (fam.tr z).β r (k N) = P.tr.β i N → z = y i N

theorem side (lat : Lattices fam j l) (hd : X.d = 3 ^ r)
    (hs : ∀ N, P.tr.a N = (fam.tr fam.lo).a (k N)) (x : ℝ) (N : ℕ) :
    X.size N = (fam.tr x).size r (k N) := by
  have f := X.lattice_side N
  rw [hd,← lat.side r,hs,fam.a_common fam.lo x,fam.side_common fam.lo x] at f
  have eq := mul_right_cancel₀ ((fam.tr x).a_pos (k N)).ne'
    (f.trans ((fam.tr x).lattice_side r (k N)).symm)
  exact_mod_cast eq

private theorem same_vacuum {m n : ℕ} [NeZero m] [NeZero n] (e : m = n)
    {b d : ℝ} (h : b = d) : Magnetic.vacuum m b 0 = Magnetic.vacuum n d 0 := by
  subst n d
  rfl

theorem identify (lat : Lattices fam j l) (form : Formulas S W) (rate : CouplingRate S)
    (hd : X.d = 3 ^ r) (hs : ∀ N, P.tr.a N = (fam.tr fam.lo).a (k N))
    (b : Bracket fam P r k) : ∃ y, Identifies X fam r k y := by
  classical
  have ex (i N : ℕ) : ∃ x : ℝ, P.tr.β i N ∈
      Icc ((fam.tr fam.lo).β r (k N)) ((fam.tr fam.hi).β r (k N)) →
      x ∈ fam.I ∧ (fam.tr x).β r (k N) = P.tr.β i N := by
    by_cases h : P.tr.β i N ∈ Icc ((fam.tr fam.lo).β r (k N)) ((fam.tr fam.hi).β r (k N))
    · obtain ⟨x,hx,f⟩ := intermediate_value_Icc fam.lt.le
        (PhysicalSector.bare_continuous (LatticeOpen.bareOf S form) rate r (k N)) h
      exact ⟨x,fun _ => ⟨hx,f⟩⟩
    · exact ⟨fam.lo,fun he => (h he).elim⟩
  choose y hy using ex
  refine ⟨y,?_⟩
  filter_upwards [b] with i h
  filter_upwards [h] with N he
  obtain ⟨hx,eq⟩ := hy i N he
  have sz := side lat hd hs (y i N) N
  exact ⟨hx,sz,eq,congrArg Complex.re (same_vacuum sz eq.symm),
    fun z hz e => (PhysicalSector.bare_strict fam r (k N)).injOn hz hx (e.trans eq.symm)⟩

def weight (S : Disk fam) (r : ℕ) (k : ℕ → ℕ) (y : ℕ → ℕ → ℝ) (i N : ℕ) : ℝ :=
  S.w (y i N) r (k N)

theorem uniform (form : Formulas S W) (g : EnergyGrid.Local S l K C) (hr : r < l*K) :
    ∃ a U : ℝ, 0 < a ∧ 0 < U ∧ ∀ N, ∀ x ∈ fam.I,
      a ≤ Real.exp (-S.w x r N) * ZP fam x r N ∧
      Real.exp (-S.w x r N) * ZP fam x r N ≤ U := by
  have size := partitionSize form Recon.partitionHolomorphic g.coupling g.bound
  have small : SmallBoxes S (l*K) := (PhysicalSector.small_iff size).mpr g.small
  obtain ⟨A,lo⟩ := small
  obtain ⟨M,up⟩ := g.bound
  refine ⟨Real.exp (-A), Real.exp (M*S.L r ^ 4), Real.exp_pos _, Real.exp_pos _,
    fun N x hx => ⟨lo r hr N x hx,?_⟩⟩
  rw [← EnergyGrid.p_eq S hx]
  exact (Complex.re_le_norm _).trans (up r N _ (EnergyGrid.inside S hx)).2

theorem vacuum (form : Formulas S W) (g : EnergyGrid.Local S l K C)
    (hr : r < l*K) {y} (idn : Identifies X fam r k y) :
    ∃ U > 0, Prices.Vacuum boxes (fun j => partition X j.1 j.2)
      (fun j => weight S r k y j.1 j.2) U := by
  obtain ⟨a,U,ha,hU,b⟩ := uniform form g hr
  refine ⟨U,hU,a,ha,mem_curry_iff.mpr ?_⟩
  filter_upwards [idn] with i h
  filter_upwards [h] with N he
  change a ≤ Real.exp (-weight S r k y i N) * partition X i N ∧
    Real.exp (-weight S r k y i N) * partition X i N ≤ U
  rw [he.2.2.2.1]
  exact b (k N) _ he.1

/-- The finite-cover input at the subtraction determined by the
coupling match. No ratio convergence or choice of sector is needed. -/
theorem cover_iff (form : Formulas S W) (g : EnergyGrid.Local S l K C)
    (hr : r < l*K) {y} (idn : Identifies X fam r k y) :
    Covered X ↔ ∃ b > 0, Window.Cover
      (fun i N => b ≤ Real.exp (-weight S r k y i N) * inserted X i N) := by
  obtain ⟨U,hU,a,ha,v⟩ := vacuum form g hr idn
  exact Window.absolute (Z := partition X) (A := inserted X)
    (w := weight S r k y) ha hU (mem_curry_iff.mp v)

/-- Only the lower bound on the undivided marked integral remains
when the small-box hypothesis can be applied. -/
theorem marked_iff (form : Formulas S W) (g : EnergyGrid.Local S l K C)
    (hr : r < l*K) {y} (idn : Identifies X fam r k y) :
    MarkedLower X ↔ ∃ b > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      b ≤ Real.exp (-weight S r k y i N) * inserted X i N := by
  obtain ⟨U,hU,a,ha,v⟩ := vacuum form g hr idn
  have w := mem_curry_iff.mp v
  constructor
  · rintro ⟨c,hh,h⟩
    refine ⟨c*a,mul_pos hh ha,?_⟩
    filter_upwards [w,h] with i hi u
    filter_upwards [hi,u] with N hn l₀
    refine (mul_le_mul_of_nonneg_left hn.1 hh.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left l₀ (Real.exp_pos _).le
  · rintro ⟨b,hb,h⟩
    refine ⟨b/U,div_pos hb hU,?_⟩
    filter_upwards [w,h] with i hi u
    filter_upwards [hi,u] with N hn l₀
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-weight S r k y i N))
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hn.2 (div_pos hb hU).le).trans
      ((div_mul_cancel₀ b hU.ne').trans_le l₀)

end MatchBox
end SectorGap

#print axioms SectorGap.MatchBox.track
#print axioms SectorGap.MatchBox.bracket_of_limit
#print axioms SectorGap.MatchBox.side
#print axioms SectorGap.MatchBox.identify
#print axioms SectorGap.MatchBox.uniform
#print axioms SectorGap.MatchBox.vacuum
#print axioms SectorGap.MatchBox.cover_iff
#print axioms SectorGap.MatchBox.marked_iff
