import SectorGap.MovingEnergy
import SectorGap.Bands
import SectorGap.CalibratedCells

/-!
# Transfer the three limits to a shorter period

The shift may oscillate forever. Refine once for the location, then
for the joint analytic limits. The observed A limit on the larger
box gives strict positivity on the shorter box by the one-sided
cost comparison. The same refinement carries P by the raw ratio.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid EnergyGrid FromMoments

variable {s : Schedule} (L : Listing s.drive)

def Reached (i : ℕ) (x H e : ℝ) : Prop :=
  x ∈ Ioo s.family.lo s.family.hi ∧ ∃ c, StrictMono c ∧
    ∃ r, LimitsAt L.scalar.disk x i c H r e

theorem capture {i : ℕ} {x H e r : ℝ} {c : ℕ → ℕ} {u : ℕ → ℝ} {B : ℝ}
    (rel : L.Relative) (hx : x ∈ Ioo s.family.lo s.family.hi)
    (t : Tendsto u atTop (𝓝 x)) (hu : ∀ j, u j ∈ Ioo s.family.lo s.family.hi)
    (hc : StrictMono c) (pos : 0 < r)
    (w : ℕ → ℝ) (tw : Tendsto w atTop (𝓝 (Real.exp (-(vol s.family i * H)))))
    (low : ∀ j, w j ≤ Real.exp (B * vol s.family i) * L.sizeA i (c j) (u j))
    (rat : Tendsto (fun j => Listing.rawRatio s.family i (c j) (u j)) atTop (𝓝 r))
    (en : Tendsto (fun j => energy (s.family.tr (u j)) i (c j)) atTop (𝓝 e)) :
    ∃ H', H' ≤ B + H ∧ Reached L i x H' e := by
  have S := cap L rel
  have R := L.rate_iff.mp s.rate
  obtain ⟨d,hd,D,P,b,q⟩ := extract S R i c
  have a₀ := moving q.ta q.da (inside L.scalar.disk (Ioo_subset_Icc_self hx))
    (t.comp hd.tendsto_atTop)
  have p₀ := moving q.tp q.dp (inside L.scalar.disk (Ioo_subset_Icc_self hx))
    (t.comp hd.tendsto_atTop)
  have ds : Tendsto (fun j => L.sizeA i (c (d j)) (u (d j))) atTop (𝓝 (D x).re) :=
    a₀.congr fun j => L.ordinary_real (Ioo_subset_Icc_self (hu (d j))) i _
  have ps : Tendsto (fun j => L.sizeP i (c (d j)) (u (d j))) atTop (𝓝 (P x).re) :=
    p₀.congr fun j => L.magnetic_real (Ioo_subset_Icc_self (hu (d j))) i _
  have g : Real.exp (-(vol s.family i * H)) ≤ Real.exp (B * vol s.family i) * (D x).re :=
    le_of_tendsto_of_tendsto' (tw.comp hd.tendsto_atTop) (ds.const_mul _) (fun j => low (d j))
  have ha : 0 < (D x).re :=
    pos_of_mul_pos_right ((Real.exp_pos _).trans_le g) (Real.exp_pos _).le
  have eq : (P x).re = (D x).re * r := tendsto_nhds_unique ps (ds.mul (rat.comp hd.tendsto_atTop))
  have hp : 0 < (P x).re := eq.symm ▸ mul_pos ha pos
  have h := q.moving_energy S R (unit_rate L i) (Ioo_subset_Icc_self hx)
    (t.comp hd.tendsto_atTop) (fun j => hu (d j)) ha hp
  have f := q.fixed S R (Ioo_subset_Icc_self hx)
    (show 0 < (b x).re by rw [q.bare_one (unit_rate L i) (Ioo_subset_Icc_self hx)]; exact one_pos)
  obtain ⟨H',hD,z⟩ := f.limits hx ha hp
  have k := tendsto_nhds_unique h (en.comp hd.tendsto_atTop)
  rw [k] at z
  refine ⟨H',?_,hx,c ∘ d,hc.comp hd,_,z⟩
  change (D x).re = Real.exp (-(vol s.family i * H')) at hD
  rw [hD,← Real.exp_add,Real.exp_le_exp] at g
  exact (mul_le_mul_iff_of_pos_left (vol_pos s.family i)).mp (by linarith only [g])

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.capture
