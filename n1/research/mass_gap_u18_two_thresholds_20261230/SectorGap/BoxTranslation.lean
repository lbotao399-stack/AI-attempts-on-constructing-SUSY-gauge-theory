import SectorGap.OnGrid
import SectorGap.ShiftDisk

/-!
# Comparison on the same finite lattice

On a common box only the displacement changes. The raw complex
integrals agree after translation. The ratio is identical and the
two energy densities differ by exactly 81. The estimate on the
compensated A readings uses an anchor on the shorter period only.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid EnergyGrid

variable (s : Schedule)

theorem offset_bounds (N : ℕ) : slope*Real.log 3/2 ≤ s.offset N ∧ s.offset N ≤ s.cost :=
  s.step_bound N

theorem moves (N : ℕ) {x : ℝ} (hx : x ∈ s.family.I) (m : s.cost ≤ x) :
    x - s.offset N ∈ s.family.I := by
  have u := s.offset_bounds N
  exact ⟨by change 0 ≤ _; linarith,by linarith [hx.2,increment]⟩

theorem z_equal (i N : ℕ) (z : ℂ) :
    s.drive.A i (N+1) z = s.drive.A (i+1) N (z+s.offset N) ∧
    s.drive.P i (N+1) z = s.drive.P (i+1) N (z+s.offset N) := by
  have r : s.drive.b i (N+1) z = s.drive.b (i+1) N (z+s.offset N) := by
    change (s.base (N+1):ℂ) + z = s.base N + (z + (s.offset N:ℂ))
    rw [offset,Complex.ofReal_sub]
    ring
  obtain ⟨a,p⟩ := PhysicalSector.same_sizes (s.same_size i N)
  simp only [Drive.A,Drive.P,a,p,r,and_self]

theorem raw (i N : ℕ) {x : ℝ} (hx : x ∈ s.family.I) (m : s.cost ≤ x) :
    Listing.rawRatio s.family i (N+1) (x-s.offset N) =
      Listing.rawRatio s.family (i+1) N x ∧
    energy (s.family.tr (x-s.offset N)) i (N+1) =
      81 * energy (s.family.tr x) (i+1) N := by
  have o := (s.translated i N (x := x) ⟨by change 0+s.cost ≤ x; linarith,hx.2⟩).2
  have n : (s.family.tr x).size (i+1) N = (s.family.tr (x-s.offset N)).size i (N+1) :=
    s.same_size i N
  have w : (s.family.tr x).side (i+1) = (s.family.tr (x-s.offset N)).side i * 3 :=
    pow_succ (3:ℝ) _
  rw [Listing.rawRatio,Listing.rawRatio,energy,energy,ratio_congr n,o,w]
  exact ⟨rfl,by rw [mul_pow,div_mul_eq_div_div]; ring⟩

theorem vol_next (i : ℕ) :
    FromMoments.vol s.family (i+1) = 81 * FromMoments.vol s.family i := by
  change ((3:ℝ)^(i+1))^4 = 81 * (3^i)^4
  rw [pow_succ (3 : ℝ) i,mul_pow]
  ring

variable {s : Schedule} (L : Listing s.drive)

theorem unit_rate (i N : ℕ) (x : ℝ) : db L.scalar.disk i N x = 1 := by
  have d : HasDerivAt (L.scalar.disk.b i N) 1 (x:ℂ) :=
    (hasDerivAt_id _).const_add (s.base N:ℂ)
  rw [db,d.deriv,Complex.one_re]

theorem cap (r : L.Relative) : PartitionSize L.scalar.disk :=
  partitionSize L.scalar.formulas Recon.partitionHolomorphic (L.rate_iff.mp s.rate)
    (L.relative_iff.mp r)

theorem cost_transfer (c : L.Count) (r : L.Relative) :
    ∃ B : ℝ, ∀ i N, ∀ x ∈ s.family.I, s.cost ≤ x →
      L.sizeA (i+1) N x ≤ Real.exp (B * FromMoments.vol s.family i) *
        L.sizeA i (N+1) (x-s.offset N) := by
  obtain ⟨D,h⟩ := L.count_iff.mp c
  obtain ⟨M,cap₀⟩ := cap L r
  refine ⟨3*D,fun i N x hx m => ?_⟩
  let y := x - s.offset N
  have hy : y ∈ s.family.I := s.moves N hx m
  have off : ‖(s.offset N:ℂ)‖ ≤ s.drive.R / 8 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (increment.le.trans (s.offset_bounds N).1)]
    change _ ≤ 16*s.cost/8
    linarith [s.cost_pos,(s.offset_bounds N).2]
  have zy : ‖(y:ℂ)‖ ≤ s.drive.R/8 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ y from hy.1)]
    exact hy.2.trans s.drive.hi
  have eq (z : ℂ) :
      Complex.exp (L.scalar.W i (N+1) z) * L.scalar.disk.F i (N+1) z =
      Complex.exp (L.scalar.W (i+1) N (z+s.offset N)) * L.scalar.disk.F (i+1) N (z+s.offset N) := by
    rw [L.scalar.formulas.F_def,L.scalar.formulas.F_def,← mul_assoc,← mul_assoc,
      ← Complex.exp_add,← Complex.exp_add,add_neg_cancel,add_neg_cancel]
    exact congrArg (Complex.exp 0 * ·) (s.z_equal i N z).1
  have b := Multiplier.shifted s.drive.pos off
    (cap₀ i (N+1)).1 (cap₀ (i+1) N).1 (L.scalar.hol i (N+1)) (L.scalar.hol (i+1) N) eq
    (L.ordinary_bound i (N+1)) (L.ordinary_bound (i+1) N) (h i (N+1)) zy
  rw [show (y:ℂ) + (s.offset N:ℂ) = (x:ℂ) by rw [← Complex.ofReal_add]; simp [y]] at b
  have q (j k : ℕ) (t : ℝ) (ht : t ∈ s.family.I) :
      ‖L.scalar.disk.F j k t‖ = L.sizeA j k t :=
    (L.assemble j k).actual s.drive.pos (inside L.scalar.disk ht)
  rw [q _ _ _ hx,q _ _ _ hy] at b
  exact b

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.offset_bounds
#print axioms SectorGap.BareRunning.Schedule.moves
#print axioms SectorGap.BareRunning.Schedule.z_equal
#print axioms SectorGap.BareRunning.Schedule.raw
#print axioms SectorGap.BareRunning.Schedule.vol_next
#print axioms SectorGap.BareRunning.Schedule.unit_rate
#print axioms SectorGap.BareRunning.Schedule.cap
#print axioms SectorGap.BareRunning.Schedule.cost_transfer
