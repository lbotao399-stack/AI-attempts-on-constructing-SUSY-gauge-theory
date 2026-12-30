import Mathlib.Analysis.Complex.LocallyUniformLimit
import SectorGap.GridRead

/-!
# Fixed-period subsequences

Use only the two holomorphic bounds and the disk equations. In
particular no twist, deficit estimate, one-point bound, or choice of
a good interval is needed for this compactness argument.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.EnergyGrid

variable {fam : CouplingFamily} {S : Disk fam} {i : ℕ} {x : ℝ}
  {c k : ℕ → ℕ} {D P b : ℂ → ℂ}

structure Normal (S : Disk fam) (i : ℕ) (c : ℕ → ℕ) (D P b : ℂ → ℂ) : Prop where
  da : DifferentiableOn ℂ D (Metric.ball 0 S.R)
  dp : DifferentiableOn ℂ P (Metric.ball 0 S.R)
  db : DifferentiableOn ℂ b (Metric.ball 0 S.R)
  ta : TendstoLocallyUniformlyOn (fun j => S.F i (c j)) D atTop (Metric.ball 0 S.R)
  tp : TendstoLocallyUniformlyOn (fun j => S.FP i (c j)) P atTop (Metric.ball 0 S.R)
  tb : TendstoLocallyUniformlyOn (fun j => deriv (S.b i (c j))) b atTop (Metric.ball 0 S.R)

/-- A three-element subfamily of the simultaneous Montel theorem. -/
theorem extract (size : PartitionSize S) (rate : CouplingRate S) (i : ℕ) (c : ℕ → ℕ) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ D P b, Normal S i (c ∘ d) D P b := by
  obtain ⟨M,hM⟩ := size
  obtain ⟨C,hC⟩ := rate
  let G : ℕ → ℕ → ℂ → ℂ
    | 0, j => S.F i (c j)
    | 1, j => S.FP i (c j)
    | _+2, j => deriv (S.b i (c j))
  let B : ℕ → ℝ
    | 0 => Real.exp (M * v S i)
    | 1 => Real.exp (M * v S i)
    | _+2 => C
  have bd : ∀ a j, DifferentiableOn ℂ (G a j) (Metric.ball 0 S.R) ∧
      ∀ z ∈ Metric.ball (0:ℂ) S.R, ‖G a j z‖ ≤ B a := by
    intro a j
    obtain ⟨f,g,z⟩ := hM i (c j)
    obtain ⟨h,t⟩ := hC i (c j)
    match a with
    | 0 => exact ⟨f,fun w hw => (z w hw).1⟩
    | 1 => exact ⟨g,fun w hw => (z w hw).2⟩
    | _+2 => exact ⟨h.deriv Metric.isOpen_ball,t⟩
  obtain ⟨d,hd,g,hg⟩ := Recon.Family.montel S.R G B S.pos bd
  exact ⟨d,hd,g 0,g 1,g 2,(hg 0).1,(hg 1).1,(hg 2).1,(hg 0).2,(hg 1).2,(hg 2).2⟩

theorem chord_floor (S : Disk fam) : ∃ ε > 0, ∀ i N, ∀ x ∈ fam.I, ∀ y ∈ fam.I,
    x < y → ε ≤ chord (S.b i N) x y := by
  obtain ⟨ε,hε,_,rate⟩ := fam.rate
  refine ⟨ε,hε,fun i N x hx y hy h => ?_⟩
  rw [chord,S.b_eq i N x hx,S.b_eq i N y hy,Complex.ofReal_re,Complex.ofReal_re,
    le_div_iff₀ (sub_pos.mpr h)]
  exact (rate i N x hx y hy h.le).1

theorem Normal.chords_b (q : Normal S i c D P b) (rate : CouplingRate S)
    (hc : StrictMono c) (hk : ∀ j, k j ≤ c j)
    (hx : x ∈ fam.I) (ht : Tendsto (fun j => node fam.lo fam.hi (c j) (k j)) atTop (𝓝 x)) :
    0 < (b x).re ∧
      Tendsto (fun j => chord (S.b i (c j)) (node fam.lo fam.hi (c j) (k j))
        (node fam.lo fam.hi (c j) (k j+1))) atTop (𝓝 (b x).re) := by
  obtain ⟨_,h⟩ := rate
  have ht' : Tendsto (fun j => node fam.lo fam.hi (c j) (k j+1)) atTop (𝓝 x) := by
    simp only [next_node]
    simpa only [add_zero] using ht.add ((width_zero fam.lo fam.hi).comp hc.tendsto_atTop)
  have t := chords (fun _ hy => inside S hy) (fun j => (h i (c j)).1)
    q.tb q.db hx (fun j => cell fam.lt (hk j)) ht ht'
  refine ⟨?_,t⟩
  obtain ⟨ε,hε,hc'⟩ := chord_floor S
  refine hε.trans_le (ge_of_tendsto' t fun j => ?_)
  obtain ⟨l,w,r⟩ := cell fam.lt (hk j)
  exact hc' i (c j) _ ⟨l,w.le.trans r⟩ _ ⟨l.trans w.le,r⟩ w

theorem cross_limit {A Q U W d V : ℝ} {α β u w t : ℕ → ℝ}
    (ha : Tendsto α atTop (𝓝 A)) (hp : Tendsto β atTop (𝓝 Q))
    (hu : Tendsto u atTop (𝓝 U)) (hw : Tendsto w atTop (𝓝 W))
    (ht : Tendsto t atTop (𝓝 d)) (hd : 0 < d) :
    Tendsto (fun j => cross V (α j) (β j) (u j) (w j) (t j))
      atTop (𝓝 (cross V A Q U W d)) :=
  ((((hw.mul ha).sub (hp.mul hu)).div ht hd.ne').const_mul _).div_const _

abbrev pointCross (S : Disk fam) (i : ℕ) (x : ℝ) (D P b : ℂ → ℂ) :=
  cross (v S i) (D x).re (P x).re (deriv D x).re (deriv P x).re (b x).re

structure ReadAt (S : Disk fam) (i : ℕ) (c k : ℕ → ℕ) (x A Q Z : ℝ) : Prop where
  node : Tendsto (fun j => (sample S i (c j) (k j)).x) atTop (𝓝 x)
  a : Tendsto (fun j => (sample S i (c j) (k j)).a) atTop (𝓝 A)
  p : Tendsto (fun j => (sample S i (c j) (k j)).p) atTop (𝓝 Q)
  z : Tendsto (fun j => (sample S i (c j) (k j)).z) atTop (𝓝 Z)

theorem Normal.read (q : Normal S i c D P b) (size : PartitionSize S) (rate : CouplingRate S)
    (hc : StrictMono c) (hk : ∀ j, k j ≤ c j)
    (hx : x ∈ fam.I) (ht : Tendsto (fun j => node fam.lo fam.hi (c j) (k j)) atTop (𝓝 x)) :
    0 < (b x).re ∧ ReadAt S i c k x (D x).re (P x).re (pointCross S i x D P b) := by
  obtain ⟨_,h⟩ := size
  obtain ⟨hb,tb⟩ := q.chords_b rate hc hk hx ht
  have ta := moving q.ta q.da (inside S hx) ht
  have tp := moving q.tp q.dp (inside S hx) ht
  have ht' : Tendsto (fun j => node fam.lo fam.hi (c j) (k j+1)) atTop (𝓝 x) := by
    simp only [next_node]
    simpa only [add_zero] using ht.add ((width_zero fam.lo fam.hi).comp hc.tendsto_atTop)
  have u := chords (fun _ hy => inside S hy) (fun j => (h i (c j)).1)
    (q.ta.deriv (.of_forall fun j => (h i (c j)).1) Metric.isOpen_ball)
    (q.da.deriv Metric.isOpen_ball) hx (fun j => cell fam.lt (hk j)) ht ht'
  have w := chords (fun _ hy => inside S hy) (fun j => (h i (c j)).2.1)
    (q.tp.deriv (.of_forall fun j => (h i (c j)).2.1) Metric.isOpen_ball)
    (q.dp.deriv Metric.isOpen_ball) hx (fun j => cell fam.lt (hk j)) ht ht'
  exact ⟨hb,ht,ta,tp,cross_limit ta tp u w tb hb⟩

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.extract
#print axioms SectorGap.EnergyGrid.Normal.read
#print axioms SectorGap.EnergyGrid.chord_floor
