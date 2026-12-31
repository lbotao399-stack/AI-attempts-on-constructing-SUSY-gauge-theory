import TrialShift.Sparse

/-! Reparametrize the same finite integrals and scalar together. The disk, exponential size and lattice stay unchanged. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift.Sparse

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

def chart (F : CouplingFamily) (K i N : ℕ) (z : ℂ) : ℂ :=
  if N = i+K then F.lo + (z-F.lo)/4 else z

theorem chart_real (F : CouplingFamily) (K i N : ℕ) (x : ℝ) :
    chart F K i N x = (reparam F K i N x : ℂ) := by
  unfold chart reparam
  split <;> simp

theorem hol (F : CouplingFamily) (K i N : ℕ) : Differentiable ℂ (chart F K i N) := by
  unfold chart
  by_cases h : N = i+K
  · simp only [if_pos h]
    fun_prop
  · simp only [if_neg h]
    fun_prop

theorem maps (S : Disk F) (K i N : ℕ) : MapsTo (chart F K i N)
    (Metric.ball (0:ℂ) S.R) (Metric.ball (0:ℂ) S.R) := by
  intro z hz
  unfold chart
  split
  · simp only [Metric.mem_ball,dist_zero_right] at hz ⊢
    have b := norm_add_le (F.lo:ℂ) ((z-F.lo)/4)
    rw [norm_div, show ‖(4:ℂ)‖ = 4 by norm_num] at b
    have a := norm_sub_le z (F.lo:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg S.lo] at a b
    linarith [S.hi,F.lt,S.pos]
  · exact hz

theorem za (F : CouplingFamily) (K i N : ℕ) (x : ℝ) :
    ZA (family F K) x i N = ZA F (reparam F K i N x) i N := by
  rw [(ZA_eq _ _ _ _).2, (ZA_eq F _ _ _).2]
  rfl

theorem zp (F : CouplingFamily) (K i N : ℕ) (x : ℝ) :
    ZP (family F K) x i N = ZP F (reparam F K i N x) i N := rfl

def disk (S : Disk F) (K : ℕ) : Disk (family F K) where
  R := S.R
  pos := S.pos
  lo := S.lo
  hi := S.hi
  w x i N := S.w (reparam F K i N x) i N
  F i N := S.F i N ∘ chart F K i N
  FP i N := S.FP i N ∘ chart F K i N
  b i N := S.b i N ∘ chart F K i N
  F_eq := by
    intro i N x hx
    rw [comp_apply,chart_real,za]
    exact S.F_eq i N _ (inside K i N hx)
  FP_eq := by
    intro i N x hx
    rw [comp_apply,chart_real,zp]
    exact S.FP_eq i N _ (inside K i N hx)
  b_eq := by
    intro i N x hx
    rw [comp_apply,chart_real]
    exact S.b_eq i N _ (inside K i N hx)

theorem bounded (s : PartitionSize S) (K : ℕ) : PartitionSize (disk S K) := by
  obtain ⟨M,h⟩ := s
  refine ⟨M,fun i N => ?_⟩
  have a := maps S K i N
  exact ⟨(h i N).1.comp (hol F K i N).differentiableOn a,
    (h i N).2.1.comp (hol F K i N).differentiableOn a, fun _ hz => (h i N).2.2 _ (a hz)⟩

end TrialShift.Sparse

#print axioms TrialShift.Sparse.chart_real
#print axioms TrialShift.Sparse.hol
#print axioms TrialShift.Sparse.maps
#print axioms TrialShift.Sparse.za
#print axioms TrialShift.Sparse.zp
#print axioms TrialShift.Sparse.bounded
