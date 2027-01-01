import SectorGap.DiskGauge

/-!
# The magnitude and lower bounds, using only action moments

On a disk the error is paid after the common subtraction. The three
absolute precisions are respectively the volume, one decrement of the
target exponential, and half of the candidate lower bound.
-/

noncomputable section
open Filter LatticeGap LatticeDag LatticeDag.Energy PhysicalSector
namespace SectorGap.FromMoments
open DiskGauge

variable {fam : CouplingFamily} (u : Bare fam)

def vol (f : CouplingFamily) (i : ℕ) := (f.tr f.lo).side i ^ 4

theorem vol_pos (f : CouplingFamily) (i : ℕ) : 0 < vol f i :=
  pow_pos (side_pos _ i) 4

def approxA (i N : ℕ) (z : ℂ) (ε : ℝ) :=
  let g := (fam.tr fam.lo).lattice i N
  (spin g).approx (scale g.n (u.W i N z) (u.b i N z)) (u.b i N z) ε

def approxP (i N : ℕ) (z : ℂ) (ε : ℝ) :=
  let g := (fam.tr fam.lo).lattice i N
  (flux g).approx (scale g.n (u.W i N z) (u.b i N z)) (u.b i N z) ε

theorem certifiedA (i N : ℕ) (z : ℂ) {ε : ℝ} (he : 0 < ε) :
    ‖u.disk.F i N z - approxA u i N z ε‖ ≤ ε := by
  let g := (fam.tr fam.lo).lattice i N
  rw [show u.disk.F i N z =
    (spin g).exactValue (scale g.n (u.W i N z) (u.b i N z)) (u.b i N z)
    from (spin_eq g _ _).symm]
  exact (spin g).certified _ _ he

theorem certifiedP (i N : ℕ) (z : ℂ) {ε : ℝ} (he : 0 < ε) :
    ‖u.disk.FP i N z - approxP u i N z ε‖ ≤ ε := by
  let g := (fam.tr fam.lo).lattice i N
  rw [show u.disk.FP i N z =
    (flux g).exactValue (scale g.n (u.W i N z) (u.b i N z)) (u.b i N z)
    from (flux_eq g _ _).symm]
  exact (flux g).certified _ _ he

def Bound : Prop :=
  ∃ M : ℝ, ∀ i N, ∀ z ∈ Metric.ball (0 : ℂ) u.R,
    ‖approxA u i N z (vol fam i)‖ ≤ Real.exp (M * vol fam i) ∧
    ‖approxP u i N z (vol fam i)‖ ≤ Real.exp (M * vol fam i)

def decrement (A V : ℝ) := Real.exp (-(A * V)) - Real.exp (-((A+1) * V))

def Anchor : Prop :=
  ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ u.R / 8 ∧
    Real.exp (-(A * vol fam i)) ≤ ‖approxA u i N y (decrement A (vol fam i))‖

def Small (k : ℕ) : Prop :=
  ∀ i < k, ∀ x ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop, b ≤ (approxP u i N x (b/2)).re

theorem pay_upper {z w : ℂ} {M V : ℝ} (p : 0 < V) (h : ‖z-w‖ ≤ V)
    (hw : ‖w‖ ≤ Real.exp (M*V)) : ‖z‖ ≤ Real.exp ((max M 0 + 1) * V) := by
  have one : 1 ≤ Real.exp (max M 0 * V) :=
    Real.one_le_exp (mul_nonneg (le_max_right _ _) p.le)
  have b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left M 0) p.le)
  rw [add_mul,one_mul,Real.exp_add]
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp V) (Real.exp_pos (max M 0 * V)).le
  linarith only [h,hw,b,norm_sub_norm_le z w,e,mul_le_mul_of_nonneg_right one p.le]

theorem bound_iff : Bound u ↔ PartitionBound u.disk := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨max M 0 + 1, fun i N z hz => ?_⟩
    have p := vol_pos fam i
    exact ⟨pay_upper p (certifiedA u i N z p) (h i N z hz).1,
      pay_upper p (certifiedP u i N z p) (h i N z hz).2⟩
  · rintro ⟨M,h⟩
    refine ⟨max M 0 + 1, fun i N z hz => ?_⟩
    have p := vol_pos fam i
    exact ⟨pay_upper p ((norm_sub_rev _ _).trans_le (certifiedA u i N z p)) (h i N z hz).1,
      pay_upper p ((norm_sub_rev _ _).trans_le (certifiedP u i N z p)) (h i N z hz).2⟩

theorem decrement_pos (A : ℝ) {V : ℝ} (p : 0 < V) : 0 < decrement A V := by
  rw [decrement,sub_pos,Real.exp_lt_exp]
  linarith

theorem decrement_le (A : ℝ) {V : ℝ} (p : 0 < V) :
    decrement (A+1) V ≤ decrement A V := by
  have step (a : ℝ) : Real.exp (-((a+1)*V)) = Real.exp (-(a*V)) * Real.exp (-V) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = decrement A V * Real.exp (-V) := by
      rw [decrement,decrement,sub_mul,← step,← step]
    _ ≤ _ := mul_le_of_le_one_right (decrement_pos A p).le (Real.exp_le_one_iff.mpr (by linarith))

theorem pay_lower {z w : ℂ} {A V : ℝ} (h : ‖z-w‖ ≤ decrement A V)
    (hw : Real.exp (-(A*V)) ≤ ‖w‖) : Real.exp (-((A+1)*V)) ≤ ‖z‖ := by
  have b := norm_sub_norm_le w z
  rw [norm_sub_rev] at b
  unfold decrement at h
  linarith

theorem anchor_iff : Anchor u ↔ OnePoint u.disk := by
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A+1,fun i N => ?_⟩
    obtain ⟨y,hy,b⟩ := h i N
    exact ⟨y,hy,pay_lower (certifiedA u i N y (decrement_pos A (vol_pos fam i))) b⟩
  · rintro ⟨A,h⟩
    refine ⟨A+1,fun i N => ?_⟩
    obtain ⟨y,hy,b⟩ := h i N
    have p := vol_pos fam i
    exact ⟨y,hy,pay_lower ((norm_sub_rev _ _).trans_le
      ((certifiedA u i N y (decrement_pos (A+1) p)).trans (decrement_le A p))) b⟩

theorem point_error (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I) {ε : ℝ} (he : 0 < ε) :
    |Real.exp (-u.disk.w x i N) * ZP fam x i N - (approxP u i N x ε).re| ≤ ε := by
  rw [← EnergyGrid.p_eq u.disk hx,EnergyGrid.p,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (certifiedP u i N x he)

theorem small_iff (k : ℕ) : Small u k ↔ LatticeOpen.SmallEach u.disk k := by
  constructor
  · intro h i hi x hx
    obtain ⟨b,hb,w⟩ := h i hi x hx
    refine ⟨b/2,half_pos hb,?_⟩
    filter_upwards [w] with N hN
    linarith [(abs_le.mp (point_error u i N hx (half_pos hb))).1]
  · intro h i hi x hx
    obtain ⟨b,hb,w⟩ := h i hi x hx
    refine ⟨b/2,half_pos hb,?_⟩
    filter_upwards [w] with N hN
    linarith [(abs_le.mp (point_error u i N hx (half_pos (half_pos hb)))).2]

end SectorGap.FromMoments

#print axioms SectorGap.FromMoments.vol_pos
#print axioms SectorGap.FromMoments.certifiedA
#print axioms SectorGap.FromMoments.certifiedP
#print axioms SectorGap.FromMoments.pay_upper
#print axioms SectorGap.FromMoments.bound_iff
#print axioms SectorGap.FromMoments.decrement_pos
#print axioms SectorGap.FromMoments.decrement_le
#print axioms SectorGap.FromMoments.pay_lower
#print axioms SectorGap.FromMoments.anchor_iff
#print axioms SectorGap.FromMoments.point_error
#print axioms SectorGap.FromMoments.small_iff
