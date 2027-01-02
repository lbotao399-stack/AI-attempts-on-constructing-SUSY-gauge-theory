import Su2Network.Root

/-! The series of the original ordered fine Pfaffian has summable charged coefficients at any fixed link, uniformly through zero mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {d : Window} {b : ℝ} {F : Chart n → ℂ} {G : Slot n → Chart n → ℂ}

theorem combine (hb : 0 ≤ b) (h : ∀ i : Slot n, Expands d i.1 i.1 (G i) b)
    (he : ∀ u, Inside d.radius u → ∑ i, G i u = F u) :
    Nonempty (Expansion d F (Fintype.card (Slot n) * b) (slotCost (d.rate/2) * b)) := by
  choose J w a hs hk hu using h
  let W := (i : Slot n) × J i
  let r (i : Slot n) (j : J i) := price d i.1 i.1 (w i j) (a i j)
  have whole := sum_fee (J:=J) (p:=r) (K:=fun _ => b) (k:=fun _ => 1)
    (q:=fun i j => ‖a i j‖ * toll d (encode (w i j)))
    hs hk (fun _ => zero_le_one)
    (fun _ _ => mul_nonneg (norm_nonneg _) (toll_pos _ _).le)
    (fun i j => (global_charge d i.1 (w i j) (a i j)).trans_eq (one_mul _).symm)
  refine ⟨⟨W,fun z => encode (w z.1 z.2),fun z => a z.1 z.2,whole.1,?_,?_,?_⟩⟩
  · simpa only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using whole.2
  · intro e
    have ht := sum_fee (J:=J) (p:=r) (K:=fun _ => b)
      (k:=fun i => Real.exp (-(d.rate/2) * length e.1.1 i.1))
      (q:=fun i j => ‖a i j‖ * marked d e (encode (w i j)))
      hs hk (fun _ => (Real.exp_pos _).le)
      (fun _ _ => mul_nonneg (norm_nonneg _) (marked_nonneg _ _ _))
      (fun i j => root_charge d e i.1 (w i j) (a i j))
    apply ht.2.trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (slots_sum e.1.1 (half_pos d.rate_pos)) hb
  intro u h₀
  simp only [decode]
  rw [← he u h₀]
  apply (hasSum_fintype _).sigma_of_hasSum (fun i => hu i u h₀)
  apply Summable.of_norm_bounded _ whole.1
  intro z
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (monomial_norm _ d.radius_pos.le h₀).trans (toll_lower _ (encode _))

def logarithm (U : Config (n*3)) (m : ℝ) (u : Chart (n*3)) : ℂ :=
  -(1/2:ℂ) * Scalar.series (relative U m (move U u)) 1

variable {β m M : ℝ} {U : Config (n*3)}

def budget (d : Window) (M : ℝ) := relativeCost d.rate M * d.radius

theorem logarithm_local (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) :
    Nonempty (Expansion d (logarithm U m)
      (Fintype.card (Slot (n*3)) * budget d M) (slotCost (d.rate/2) * budget d M)) := by
  have hh := relative_rows h hm hM hd
  have hb := mul_nonneg (relativeCost_pos d.rate_pos (hm.trans hM)).le d.radius_pos.le
  exact combine (G:=fun i u => -(1/2:ℂ) * diagonal (relative U m (move U u)) i)
    hb (diagonal_rows hh hb hd.logs) (fun _ hu => diagonal_total hh hb hd.logs hu)

theorem logarithm_physical {V : Config (n*3)} (e : Even n)
    (h : U ∈ closure {W | gaugeDensity β W ≠ 0})
    (hv : V ∈ closure {W | gaugeDensity β W ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) {u : Chart (n*3)} (hu : Inside d.radius u) (he : move U u = actual V) :
    logarithm U m u = ((vacuumLog V m - vacuumLog U m : ℝ) : ℂ) := by
  rw [logarithm,he,physical_series e h hv hm hM]
  rw [← he]
  exact in_ball _ hd (hm.trans hM) hu

end XuGap.Su2Construction.Network
end
