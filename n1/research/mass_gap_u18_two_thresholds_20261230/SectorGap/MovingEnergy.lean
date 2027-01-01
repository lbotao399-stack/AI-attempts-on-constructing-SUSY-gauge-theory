import SectorGap.TwistStrip

/-!
# Compactness for moving energy measurements

Values and derivatives are evaluated at the same moving real point.
The limiting point can be an endpoint. The energy identity is used
only at the interior points of the approximating sequence.
-/

noncomputable section
open Filter Set Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {x : ℝ}
  {c : ℕ → ℕ} {D P b : ℂ → ℂ} {u : ℕ → ℝ}

theorem Normal.bare_one (q : Normal S i c D P b)
    (unit : ∀ j y, EnergyGrid.db S i j y = 1) (hx : x ∈ fam.I) : (b x).re = 1 := by
  have t := moving q.tb q.db (inside S hx) (tendsto_const_nhds (x := x))
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun j => (unit (c j) x).symm)

theorem Normal.moving_energy (q : Normal S i c D P b)
    (size : PartitionSize S) (rate : CouplingRate S)
    (unit : ∀ j y, EnergyGrid.db S i j y = 1) (hx : x ∈ fam.I)
    (ht : Tendsto u atTop (𝓝 x)) (hu : ∀ j, u j ∈ Ioo fam.lo fam.hi)
    (ha : 0 < (D x).re) (hp : 0 < (P x).re) :
    Tendsto (fun j => energy (fam.tr (u j)) i (c j)) atTop
      (𝓝 (pointCross S i x D P b / ((D x).re * (P x).re))) := by
  have hd : 0 < (b x).re := by rw [q.bare_one unit hx]; exact one_pos
  obtain ⟨M,h⟩ := size
  have m := inside S hx
  have a₁ := moving q.ta q.da m ht
  have p₁ := moving q.tp q.dp m ht
  have b₁ := moving q.tb q.db m ht
  have d₁ := moving (q.ta.deriv (.of_forall fun j => (h i (c j)).1) Metric.isOpen_ball)
    (q.da.deriv Metric.isOpen_ball) m ht
  have f₁ := moving (q.tp.deriv (.of_forall fun j => (h i (c j)).2.1) Metric.isOpen_ball)
    (q.dp.deriv Metric.isOpen_ball) m ht
  have z := cross_limit (V := v S i) a₁ p₁ d₁ f₁ b₁ hd
  refine (z.div (a₁.mul p₁) (mul_pos ha hp).ne').congr' ?_
  filter_upwards [p₁.eventually (Ioi_mem_nhds hp)] with j pos
  exact (energy_cross (i := i) (N := c j) ⟨M,h⟩ rate (hu j) pos
    (by rw [unit]; exact one_pos)).symm

theorem Normal.first_pos (q : Normal S i c D P b) (hx : x ∈ fam.I)
    (tc : Tendsto c atTop atTop) (w : TwistBound S)
    (l : ∃ a₀ > 0, ∀ᶠ N in atTop, a₀ ≤ p S i N x) :
    0 < (D x).re ∧ 0 < (P x).re := by
  have a₀ := moving q.ta q.da (inside S hx) (tendsto_const_nhds (x := x))
  have p₀ := moving q.tp q.dp (inside S hx) (tendsto_const_nhds (x := x))
  obtain ⟨b₀,h,hb⟩ := l
  have f : b₀ ≤ (P x).re := ge_of_tendsto p₀ (tc.eventually hb)
  have g : (P x).re ≤ (D x).re + b₀/2 := by
    refine le_of_tendsto_of_tendsto p₀ (a₀.add_const _) ?_
    filter_upwards [tc.eventually (w i x hx _ (half_pos h))] with j t
    change p S i (c j) x ≤ a S i (c j) x + b₀/2
    rw [p_eq S hx,a_eq S hx]
    exact t
  exact ⟨by linarith,h.trans_le f⟩

/-- A finite bound on all interior energies at all sufficiently fine
cutoffs of one fixed period. There is no cell or energy input. -/
theorem first_bound (size : PartitionSize S) (rate : CouplingRate S)
    (unit : ∀ j y, EnergyGrid.db S i j y = 1) (w : TwistBound S)
    (l : ∀ x ∈ fam.I, ∃ a₀ > 0, ∀ᶠ N in atTop, a₀ ≤ p S i N x) :
    ∃ K : ℝ, ∀ᶠ N in atTop, ∀ x ∈ Ioo fam.lo fam.hi, |energy (fam.tr x) i N| ≤ K := by
  by_contra no
  have sel (k : ℕ) : ∃ N ≥ k, ∃ x ∈ Ioo fam.lo fam.hi, (k:ℝ) < |energy (fam.tr x) i N| := by
    by_contra! bad
    exact no ⟨k,eventually_atTop.2 ⟨k,bad⟩⟩
  choose c hc x hx hi using sel
  have tc : Tendsto c atTop atTop := tendsto_atTop_mono hc tendsto_id
  obtain ⟨y,hy,k,hk,t⟩ := isCompact_Icc.tendsto_subseq (fun j => Ioo_subset_Icc_self (hx j))
  obtain ⟨d,hd,D,P,b,q⟩ := extract size rate i (c ∘ k)
  have m := (hk.comp hd).tendsto_atTop
  obtain ⟨a₀,p₀⟩ := q.first_pos hy (tc.comp m) w (l _ hy)
  have e := q.moving_energy size rate unit hy (t.comp hd.tendsto_atTop)
    (fun j => hx (k (d j))) a₀ p₀
  have a : Tendsto (fun j => (k (d j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp m
  exact (not_tendsto_atTop_of_tendsto_nhds e.abs)
    (tendsto_atTop_mono (fun j => (hi (k (d j))).le) a)

end SectorGap.EnergyGrid

#print axioms SectorGap.EnergyGrid.Normal.bare_one
#print axioms SectorGap.EnergyGrid.Normal.moving_energy
#print axioms SectorGap.EnergyGrid.Normal.first_pos
#print axioms SectorGap.EnergyGrid.first_bound
