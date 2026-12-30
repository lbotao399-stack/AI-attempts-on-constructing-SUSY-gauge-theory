import SectorGap.GridNormal
import SectorGap.GridTrack

/-!
# The moving readings and the fixed-coupling energy have the same limit

The only divisions by vacuum values here occur after their limiting
values are known to be strictly positive.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {x : ℝ}
  {c k : ℕ → ℕ} {D P b : ℂ → ℂ} {A Q Z H r e : ℝ}

structure Fixed (S : Disk fam) (i : ℕ) (x : ℝ) (c : ℕ → ℕ) (A Q Z : ℝ) : Prop where
  ta : Tendsto (fun j => a S i (c j) x) atTop (𝓝 A)
  tp : Tendsto (fun j => p S i (c j) x) atTop (𝓝 Q)
  te : x ∈ Ioo fam.lo fam.hi → 0 < A → 0 < Q →
    Tendsto (fun j => energy (fam.tr x) i (c j)) atTop (𝓝 (Z / (A*Q)))

theorem Normal.fixed (q : Normal S i c D P b) (size : PartitionSize S) (rate : CouplingRate S)
    (hx : x ∈ fam.I) (h : 0 < (b x).re) :
    Fixed S i x c (D x).re (P x).re (pointCross S i x D P b) := by
  obtain ⟨_,hs⟩ := size
  have m := inside S hx
  have atx {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
      (t : TendstoLocallyUniformlyOn g f atTop (Metric.ball 0 S.R)) :
      Tendsto (fun j => (g j x).re) atTop (𝓝 (f x).re) :=
    (Complex.continuous_re.tendsto _).comp (t.tendsto_at m)
  have ta := atx q.ta
  have tp := atx q.tp
  have tb := atx q.tb
  refine ⟨ta,tp,fun mem ha hp => ?_⟩
  have u := atx (q.ta.deriv (.of_forall fun j => (hs i (c j)).1) Metric.isOpen_ball)
  have w := atx (q.tp.deriv (.of_forall fun j => (hs i (c j)).2.1) Metric.isOpen_ball)
  have tz := cross_limit (V := v S i) ta tp u w tb h
  refine (tz.div (ta.mul tp) (mul_pos ha hp).ne').congr' ?_
  filter_upwards [tp.eventually (Ioi_mem_nhds hp),tb.eventually (Ioi_mem_nhds h)] with j pj dj
  exact (energy_cross (i := i) (N := c j) ⟨_,hs⟩ rate mem pj dj).symm

theorem Fixed.limits (f : Fixed S i x c A Q Z) (hx : x ∈ Ioo fam.lo fam.hi)
    (ha : 0 < A) (hp : 0 < Q) :
    ∃ H, A = Real.exp (-(v S i * H)) ∧ LimitsAt S x i c H (Q/A) (Z/(A*Q)) := by
  have h := Ioo_subset_Icc_self hx
  have hv := volume S i
  let H := -(Real.log A) / v S i
  have he : A = Real.exp (-(v S i * H)) := by
    rw [show -(v S i * H) = Real.log A by unfold H; field_simp <;> ring, Real.exp_log ha]
  refine ⟨H,he,div_pos hp ha,?_,?_,f.te hx ha hp⟩
  · change Tendsto _ _ (𝓝 (Real.exp (-(v S i * H))))
    rw [← he]
    exact f.ta.congr fun j => a_eq S h i (c j)
  · exact (f.tp.div f.ta ha.ne').congr fun j => (ratio_eq S h i (c j)).symm

theorem Fixed.identify (f : Fixed S i x c A Q Z) (hx : x ∈ Ioo fam.lo fam.hi)
    (t : LimitsAt S x i c H r e) :
    A = Real.exp (-(v S i * H)) ∧ 0 < Q ∧ Z = e*(A*Q) := by
  have h := Ioo_subset_Icc_self hx
  have ha : A = Real.exp (-(v S i * H)) :=
    tendsto_nhds_unique (f.ta.congr fun j => a_eq S h i (c j)) t.vacuum
  have ap : 0 < A := ha.symm ▸ Real.exp_pos _
  have rel : Q / A = r := tendsto_nhds_unique
    ((f.tp.div f.ta ap.ne').congr fun j => (ratio_eq S h i (c j)).symm) t.ratio
  have qp : 0 < Q := ((div_eq_iff ap.ne').mp rel).symm ▸ mul_pos t.pos ap
  exact ⟨ha,qp,(div_eq_iff (mul_pos ap qp).ne').mp (tendsto_nhds_unique (f.te hx ap qp) t.energy)⟩

theorem cut {d : ℕ → ℕ} (hd : StrictMono d) (t : LimitsAt S x i c H r e) :
    LimitsAt S x i (c ∘ d) H r e :=
  ⟨t.pos,t.vacuum.comp hd.tendsto_atTop,t.ratio.comp hd.tendsto_atTop,
    t.energy.comp hd.tendsto_atTop⟩

theorem compare (size : PartitionSize S) (rate : CouplingRate S)
    (hc : StrictMono c) (hk : ∀ j, k j ≤ c j)
    (hx : x ∈ fam.I) (ht : Tendsto (fun j => node fam.lo fam.hi (c j) (k j)) atTop (𝓝 x)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ A Q Z, ReadAt S i (c ∘ d) (k ∘ d) x A Q Z ∧
      Fixed S i x (c ∘ d) A Q Z := by
  obtain ⟨d,hd,D,P,b,h⟩ := extract size rate i c
  obtain ⟨hb,r⟩ := h.read size rate (hc.comp hd) (k := k ∘ d)
    (fun j => hk (d j)) hx (ht.comp hd.tendsto_atTop)
  exact ⟨d,hd,_,_,_,r,h.fixed size rate hx hb⟩

/-- In particular this also works for a fixed endpoint. -/
theorem at_point (size : PartitionSize S) (rate : CouplingRate S)
    (hc : StrictMono c) (hx : x ∈ fam.I) :
    ∃ d k : ℕ → ℕ, StrictMono d ∧ (∀ j, k j ≤ c (d j)) ∧
      ∃ A Q Z, ReadAt S i (c ∘ d) k x A Q Z ∧ Fixed S i x (c ∘ d) A Q Z := by
  obtain ⟨m,hm,t⟩ := track fam.lt hx
  obtain ⟨d,hd,A,Q,Z,r,f⟩ := compare (i := i) size rate hc (k := m ∘ c)
    (fun j => hm (c j)) hx (t.comp hc.tendsto_atTop)
  exact ⟨d,m ∘ c ∘ d,hd,fun j => hm _,A,Q,Z,r,f⟩

theorem at_cells (size : PartitionSize S) (rate : CouplingRate S)
    (hc : StrictMono c) (hk : ∀ j, k j ≤ c j) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ x ∈ fam.I, ∃ A Q Z,
      ReadAt S i (c ∘ d) (k ∘ d) x A Q Z ∧ Fixed S i x (c ∘ d) A Q Z := by
  obtain ⟨x,hx,u,hu,t⟩ := select fam.lt hk
  obtain ⟨d,hd,A,Q,Z,r,f⟩ := compare (i := i) size rate (hc.comp hu) (k := k ∘ u)
    (fun j => hk (u j)) hx t
  exact ⟨u ∘ d,hu.comp hd,x,hx,A,Q,Z,r,f⟩

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.Normal.fixed
#print axioms SectorGap.EnergyGrid.Fixed.limits
#print axioms SectorGap.EnergyGrid.Fixed.identify
#print axioms SectorGap.EnergyGrid.at_point
#print axioms SectorGap.EnergyGrid.at_cells
