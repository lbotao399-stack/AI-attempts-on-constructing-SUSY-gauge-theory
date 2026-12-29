import WardLib.Glue
import WardDag.GroupFacts
import WardDag.SpectrumModel
import WardDag.ModelExists
import WardDag.Dictionary
import WardDag.FrameExists
import WardDag.HookExists
import WardDag.TensorExists
import WardDag.ProductExists
import WardDag.RadialExists
import WardDag.SheetExists
import WardDag.ChargeExists
import WardDag.Goal
import WardDag.GapBack

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
open Ward

theorem WardProof.Goal.lowMomentum_meas : Measurable lowMomentum := by
  unfold lowMomentum
  exact ((continuous_fst.comp XuGap.splitPosition_continuous).prodMk
    (continuous_snd.comp XuGap.splitPosition_continuous).neg).measurable

theorem WardProof.Goal.null_joint {H : Type} (μ : H → Measure XuGap.FourMomentum) (S : Set XuGap.FourMomentum)
    (h : XuGap.jointSupport μ ⊆ S) (v : H) : μ v Sᶜ = 0 := by
  refine measure_null_of_locally_null _ fun p hp => ?_
  by_contra q
  push_neg at q
  exact hp (h fun U o m => ⟨v, q U (mem_nhdsWithin_of_mem_nhds (o.mem_nhds m))⟩)

theorem WardProof.Goal.cut_low {T : Theory} (b : Base T) (e : ℝ) :
    LinearMap.range (b.J.cut e).toLinearMap = T.U.low e := by
  have k : b.J.cut e = b.K.read ({p | p 0 ≤ e}.indicator 1) := by
    rw [XuGap.JointSpectrum.cut, b.read _ (XuGap.energySymbol_bounded e)]
    congr 1
  have i := (b.J.cut_band e).idem
  ext v
  rw [b.K.low, ← k]
  constructor
  · rintro ⟨w, rfl⟩
    exact i w
  · exact fun h => ⟨v, h⟩

theorem WardProof.Goal.mass_low (p : E4) : (lowMomentum p).1 = p 0 ∧ ‖(lowMomentum p).2‖ ^ 2 = spaceSq p := by
  constructor
  · rfl
  · simp only [lowMomentum, norm_neg, PiLp.norm_sq_eq_of_L2, spaceSq, Real.norm_eq_abs, sq_abs]
    rfl

theorem WardProof.Goal.gapped_null {T : Theory} (b : Base T) {e : ℝ}
    (h : ∀ q ∈ XuGap.jointSupport b.J.μ, q = 0 ∨ e ^ 2 ≤ q.1 ^ 2 - ‖q.2‖ ^ 2) (v : T.H) :
    b.K.μ v (gapped e)ᶜ = 0 := by
  let S : Set XuGap.FourMomentum := {q | q = 0 ∨ e ^ 2 ≤ q.1 ^ 2 - ‖q.2‖ ^ 2}
  have a := WardProof.Goal.null_joint b.J.μ S h v
  rw [b.measure] at a
  have a' : b.K.μ v (lowMomentum ⁻¹' Sᶜ) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_map_apply WardProof.Goal.lowMomentum_meas.aemeasurable _).trans a.le)
  refine measure_mono_null (t := lowMomentum ⁻¹' Sᶜ ∪ forwardConeᶜ) ?_ (measure_union_null a' (b.K.support v))
  intro p hp
  by_contra n
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at n
  obtain ⟨n, f⟩ := n
  refine hp ?_
  obtain ⟨m0, m1⟩ := WardProof.Goal.mass_low p
  rcases n with n | n
  · left
    have s : spaceSq p = 0 := by rw [← m1, n]; simp
    have t : p 0 = 0 := by rw [← m0, n]; rfl
    have z : ∀ k : Fin 3, p k.succ = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (p (Fin.succ k))).mp s k (Finset.mem_univ k)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    ext i
    exact Fin.cases t z i
  · right
    rw [m0, m1] at n
    exact ⟨f.1, n⟩

/-- **The final assembly.** T1-T11 and N16 give `GapOfTheory`. T4 is not used directly. -/
theorem WardProof.Goal (t1 : Ward.GroupFacts) (t2 : Ward.SpectrumModel) (t3 : Ward.ModelExists)
    (t5 : Ward.FrameExists) (t6 : Ward.HookExists) (t7 : Ward.TensorExists) (t8 : Ward.ProductExists)
    (t9 : Ward.RadialExists) (t10 : Ward.SheetExists) (t11 : Ward.ChargeExists) (n16 : Ward.GapBack) :
    Ward.Goal := by
  intro T s
  obtain ⟨g1, g2, g3⟩ := t1
  obtain ⟨b⟩ := t2 T s
  obtain ⟨M, rfl⟩ := t3 T s b
  obtain ⟨⟨Fr, hw⟩, real, cover⟩ := t5 T s M
  obtain ⟨Hk, B₀, law, act⟩ := t6 T s M Fr
  obtain ⟨Y⟩ := t7 T s M Fr
  obtain ⟨w⟩ := t8 T s M Fr Hk
  obtain ⟨rad, grad⟩ := t9 T s M Fr Y
  obtain ⟨d₁, d₂, Δ, K, sheet⟩ := t10 T s M Fr law.weights Hk w
  obtain ⟨κ, hκ, charge⟩ := t11 T s M
  have sp : XuGap.SpacelikeInputs w.X law.weights Δ K := fun x₀ h₀ =>
    ⟨grad x₀ h₀, fun u hu h => sheet x₀ h₀ u hu h⟩
  obtain ⟨e, e0, -, cut, supp⟩ := GlueLemma.gap_of_spacelike_tensors law act w.X rad sp real cover hκ charge
  refine n16 T s M.K e e0 ?_ (WardProof.Goal.gapped_null M.toBase supp)
  rw [← WardProof.Goal.cut_low M.toBase e, ← M.vacuum]
  exact cut

end GoT
#print axioms GoT.WardProof.Goal
