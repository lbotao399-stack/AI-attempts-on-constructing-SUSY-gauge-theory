import SectorGap.BoxTranslation

/-!
# Pointwise magnetic comparison on half the coupling interval

Only the first period needs the upper half. The argument first
upgrades pointwise comparison to a uniform tail at fixed period.
The displaced coupling in the previous box can then depend on
the cutoff. No limit for the displacement is assumed.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ}

def AtPeriod (S : Disk fam) (i : ℕ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N in atTop, p S i N x ≤ a S i N x + ε

theorem uniform_period (size : PartitionSize S) (rate : CouplingRate S)
    (w : ∀ x ∈ fam.I, AtPeriod S i x) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x ∈ fam.I, p S i N x ≤ a S i N x + ε := by
  by_contra no
  obtain ⟨c,hc,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  have sel (j : ℕ) : ∃ x ∈ fam.I, a S i (c j) x + ε < p S i (c j) x := by
    have q := bad j
    push_neg at q
    exact q
  choose x hx h using sel
  obtain ⟨y,hy,k,hk,t⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨d,hd,D,P,b,q⟩ := extract size rate i (c ∘ k)
  have m := inside S hy
  have a₁ := moving q.ta q.da m (t.comp hd.tendsto_atTop)
  have p₁ := moving q.tp q.dp m (t.comp hd.tendsto_atTop)
  have low : (D y).re + ε ≤ (P y).re :=
    le_of_tendsto_of_tendsto' (a₁.add_const _) p₁ (fun j => (h (k (d j))).le)
  have a₂ := moving q.ta q.da m (tendsto_const_nhds (x := y))
  have p₂ := moving q.tp q.dp m (tendsto_const_nhds (x := y))
  have top : (P y).re ≤ (D y).re + ε/2 :=
    le_of_tendsto_of_tendsto p₂ (a₂.add_const _)
      (((hc.comp hk).comp hd).tendsto_atTop.eventually (w y hy _ (half_pos he)))
  linarith

end SectorGap.EnergyGrid

namespace SectorGap.BareRunning.Schedule
open ZeroGrid EnergyGrid
variable {s : Schedule} (L : Listing s.drive)

/-- The test is on the original ratio and the absolute zero product. -/
def StripTwist : Prop :=
  ∀ i, ∀ x ∈ s.family.I, i = 0 ∨ x ≤ s.cost →
    ∀ ε > 0, ∀ᶠ N in atTop, L.sizeP i N x ≤ L.sizeA i N x + ε

theorem strip_iff (c : L.Count) (r : L.Relative) :
    StripTwist L ↔ TwistBound L.scalar.disk := by
  have size := cap L r
  have rate := L.rate_iff.mp s.rate
  constructor
  · intro w
    obtain ⟨B,t⟩ := cost_transfer L c r
    have per (i : ℕ) : ∀ x ∈ s.family.I, AtPeriod L.scalar.disk i x := by
      induction i with
      | zero =>
        intro x hx ε he
        filter_upwards [w 0 x hx (Or.inl rfl) ε he] with N u
        rw [L.magnetic_real hx,L.ordinary_real hx]
        exact u
      | succ i ih =>
        intro x hx ε he
        by_cases u : x ≤ s.cost
        · filter_upwards [w (i+1) x hx (Or.inr u) ε he] with N b
          rw [L.magnetic_real hx,L.ordinary_real hx]
          exact b
        have m := (lt_of_not_ge u).le
        let E := Real.exp (B * FromMoments.vol s.family i)
        have hp : 0 < E := Real.exp_pos _
        have old := uniform_period size rate ih (ε/E) (div_pos he hp)
        filter_upwards [(tendsto_add_atTop_nat 1).eventually old] with N b
        have y := s.moves N hx m
        have a₀ := b _ y
        change p L.scalar.disk i (N+1) (x-s.offset N) ≤
          a L.scalar.disk i (N+1) (x-s.offset N) + ε/E at a₀
        rw [L.magnetic_real y,L.ordinary_real y] at a₀
        rw [L.magnetic_real hx,L.ordinary_real hx]
        have k := t i N x hx m
        have z : 0 ≤ L.sizeA (i+1) N x := norm_nonneg _
        let q := Listing.rawRatio s.family (i+1) N x
        have f : L.sizeA i (N+1) (x-s.offset N) * q ≤
            L.sizeA i (N+1) (x-s.offset N) + ε/E := by
          rw [Listing.sizeP,(s.raw i N hx m).1] at a₀
          exact a₀
        change L.sizeA (i+1) N x * q ≤ _
        by_cases l : q ≤ 1
        · exact (mul_le_of_le_one_right z l).trans (le_add_of_nonneg_right he.le)
        have big := mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (le_of_not_ge l))
        have g := mul_le_mul_of_nonneg_left f hp.le
        rw [mul_add,mul_div_cancel₀ _ hp.ne'] at g
        change L.sizeA (i+1) N x * (q-1) ≤
          E * L.sizeA i (N+1) (x-s.offset N) * (q-1) at big
        linarith only [big,g]
    intro i x hx ε he
    filter_upwards [per i x hx ε he] with N b
    rw [p_eq L.scalar.disk hx,a_eq L.scalar.disk hx] at b
    exact b
  · intro w i x hx _ ε he
    filter_upwards [w i x hx ε he] with N b
    rw [← L.magnetic_real hx,← L.ordinary_real hx,p_eq _ hx,a_eq _ hx]
    exact b

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.EnergyGrid.uniform_period
#print axioms SectorGap.BareRunning.Schedule.strip_iff
