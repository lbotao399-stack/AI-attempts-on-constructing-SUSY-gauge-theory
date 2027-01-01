import PressureDrift.Motion

/-! The inverse change of coupling is a uniform stretch. Bound the cost of looking at either end of the physical matching. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {α : ℝ}

def Transport (F : CouplingFamily) (C α k D : ℝ) (g h : ℝ → ℝ) : Prop :=
  ∃ ξ, Stretch F.lo F.hi k (F.lo+C) (F.lo+3*C+α) ξ ∧
    ∀ x ∈ Icc (F.lo+C) (F.lo+3*C+α), ξ x ≤ x-α ∧ g (ξ x) = D*h x

theorem coupling_map (lat : Lattices F j l) (S : Disk F)
    (width : F.lo+4*C ≤ F.hi) (hc : 0 < C) (s : α ≤ C)
    (e : Displaced F (l*K) K C α) :
    ∃ k > 0, k ≤ 1 ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      Transport F C α k (((3:ℝ)^(l*K))^4)
        (diff S (l*K) i (N+K)) (diff S (l*K) (i+1) N) := by
  obtain ⟨c,hc',D,rate⟩ := F.rate
  have step := rate 0 0 _ (left_mem_Icc.mpr F.lt.le) _ (right_mem_Icc.mpr F.lt.le) F.lt.le
  have cd := le_of_mul_le_mul_right (step.1.trans step.2) (sub_pos.mpr F.lt)
  have hd := hc'.trans_le cd
  let I := Icc (F.lo+C) (F.lo+3*C+α)
  have front : I ⊆ F.I := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨c/D, by positivity,(div_le_one hd).mpr cd,?_⟩
  unfold Displaced at e
  filter_upwards [e] with i hi
  filter_upwards [hi] with N r
  choose! ξ mem eq using r
  have sub : MapsTo ξ I F.I := fun x hx =>
    ⟨by linarith [(mem x hx).1,hx.1],by linarith [(mem x hx).2,hx.2]⟩
  have m (x) (hx : x ∈ I) (y) (hy : y ∈ I) (xy : x ≤ y) :
      0 ≤ ξ y - ξ x ∧ (c/D)*(y-x) ≤ ξ y - ξ x ∧ ξ y - ξ x ≤ (D/c)*(y-x) := by
    obtain ⟨a,b⟩ := rate ((i+1)*(l*K)) N x (front hx) y (front hy) xy
    rw [eq x hx,eq y hy] at a b
    have le : ξ x ≤ ξ y := by
      by_contra! u
      have g := (rate (i*(l*K)) (N+K) _ (sub hy) _ (sub hx) u.le).1
      linarith [mul_pos hc' (sub_pos.mpr u),mul_nonneg hc'.le (sub_nonneg.mpr xy)]
    obtain ⟨v,z⟩ := rate (i*(l*K)) (N+K) _ (sub hx) _ (sub hy) le
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd,le_div_iff₀ hc']
    exact ⟨sub_nonneg.mpr le,by linarith,by linarith⟩
  refine ⟨ξ,⟨sub,?_,fun x hx y hy le => (m x hx y hy le).2.1⟩,
    fun x hx => ⟨(mem x hx).2,box_change lat S i N (eq x hx)⟩⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (D/c)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with u | u
  · obtain ⟨a,_,b⟩ := m x hx y hy u
    rw [abs_sub_comm, abs_of_nonneg a, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr u)]
    exact b
  · obtain ⟨a,_,b⟩ := m y hy x hx u
    rw [abs_of_nonneg a, abs_of_nonneg (sub_nonneg.mpr u)]
    exact b

end PressureDrift

#print axioms PressureDrift.coupling_map
