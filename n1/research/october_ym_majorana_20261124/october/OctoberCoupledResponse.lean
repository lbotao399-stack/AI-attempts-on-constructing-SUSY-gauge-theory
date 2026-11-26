-- SPDX-License-Identifier: Apache-2.0
import YM.UVNext.COUPLING_RESET.Root

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Shooting
open YM.UVNext.CouplingReset Set Function Filter
open scoped Topology

variable {I J : Set ℝ} {κ ν K L : ℝ} {F G : ℝ → ℝ → ℝ}

/-- Two original one-dial responses and cross bounds control arbitrary simultaneous residual errors.
The first argument of each physical residual is the mass, the second the gauge correction. -/
theorem coupled_inverse (hF : Response I J κ F)
    (hG : Response J I ν (fun b m => G m b))
    (hK : 0 ≤ K) (hL : 0 ≤ L) (det : 0 < κ*ν-K*L)
    (crossF : ∀ m ∈ I, ∀ n ∈ I, ∀ b ∈ J, |F n b-F m b| ≤ K*|n-m|)
    (crossG : ∀ m ∈ I, ∀ a ∈ J, ∀ b ∈ J, |G m b-G m a| ≤ L*|b-a|)
    {m n a b : ℝ} (hm : m ∈ I) (hn : n ∈ I) (ha : a ∈ J) (hb : b ∈ J) :
    |b-a| ≤ (ν*|F n b-F m a|+K*|G n b-G m a|)/(κ*ν-K*L) ∧
    |n-m| ≤ (L*|F n b-F m a|+κ*|G n b-G m a|)/(κ*ν-K*L) := by
  have fb := (le_div_iff₀ hF.margin).mp (hF.inverse hn ha hb)
  have gm := (le_div_iff₀ hG.margin).mp (hG.inverse ha hm hn)
  have f : |b-a| *κ ≤ |F n b-F m a|+K*|n-m| := by
    calc
      _ ≤ |F n b-F n a| := fb
      _ ≤ |F n b-F m a|+|F m a-F n a| := abs_sub_le ..
      _ ≤ _ := by rw [abs_sub_comm (F m a) (F n a)]; gcongr; exact crossF m hm n hn a ha
  have g : |n-m| *ν ≤ L*|b-a|+|G n b-G m a| := by
    calc
      _ ≤ |G n a-G m a| := gm
      _ ≤ |G n a-G n b|+|G n b-G m a| := abs_sub_le ..
      _ ≤ _ := by rw [abs_sub_comm (G n a) (G n b)]; gcongr; exact crossG n hn a ha b hb
  constructor
  · apply (le_div_iff₀ det).mpr
    nlinarith only [mul_le_mul_of_nonneg_left f hG.margin.le, mul_le_mul_of_nonneg_left g hK]
  · apply (le_div_iff₀ det).mpr
    nlinarith only [mul_le_mul_of_nonneg_left f hL, mul_le_mul_of_nonneg_left g hF.margin.le]

/-- Solve on each coordinate with the published scalar theorem. Their composition is a
continuous self-map of the closed mass interval, including single-point intervals. -/
theorem coupled_zero {l u a b : ℝ} (hmu : l ≤ u) (hbeta : a ≤ b)
    (hF : Response (Icc l u) (Icc a b) κ F)
    (hG : Response (Icc a b) (Icc l u) ν (fun v m => G m v))
    (gaugeFaces : ∀ m ∈ Icc l u, F m a ≤ 0 ∧ 0 ≤ F m b)
    (massFaces : ∀ v ∈ Icc a b, G l v ≤ 0 ∧ 0 ≤ G u v) :
    ∃ m ∈ Icc l u, ∃ v ∈ Icc a b, F m v = 0 ∧ G m v = 0 := by
  obtain ⟨d, hd, hc, _⟩ := solve hF (lo:=fun _ => a) (hi:=fun _ => b)
    (fun m hm => ⟨hbeta, Set.Subset.rfl, gaugeFaces m hm⟩)
  obtain ⟨e, he, hec, _⟩ := solve hG (lo:=fun _ => l) (hi:=fun _ => u)
    (fun v hv => ⟨hmu, Set.Subset.rfl, massFaces v hv⟩)
  have within (m) (hm : m ∈ Icc l u) := he.admissible (hd.admissible hm)
  have cont : ContinuousOn (fun m => m - e (d m)) (Icc l u) :=
    continuousOn_id.sub (hec.comp hc hd.admissible)
  have low := (within l (left_mem_Icc.mpr hmu)).1
  have high := (within u (right_mem_Icc.mpr hmu)).2
  obtain ⟨m, hm, hz⟩ := intermediate_value_Icc hmu cont
    ⟨sub_nonpos.mpr low, sub_nonneg.mpr high⟩
  have eq : m = e (d m) := sub_eq_zero.mp hz
  exact ⟨m, hm, d m, hd.admissible hm, hd.sol m hm, (congrArg (fun t => G t (d m)) eq).trans (he.sol (d m) (hd.admissible hm))⟩

/-- For any parameter topology the selected simultaneous zero is continuous and unique.
Only transport at each fixed legal pair is required in the external parameter. -/
theorem coupled_solve {ι : Type*} [TopologicalSpace ι] {l u a b : ℝ} (hm : l ≤ u) (hb : a ≤ b)
    {F G : ι → ℝ → ℝ → ℝ}
    (gauge : ∀ x, Response (Icc l u) (Icc a b) κ (F x))
    (mass : ∀ x, Response (Icc a b) (Icc l u) ν (fun v m => G x m v))
    (hK : 0 ≤ K) (hL : 0 ≤ L) (det : 0 < κ*ν-K*L)
    (crossF : ∀ x, ∀ m ∈ Icc l u, ∀ n ∈ Icc l u, ∀ v ∈ Icc a b, |F x n v-F x m v| ≤ K*|n-m|)
    (crossG : ∀ x, ∀ m ∈ Icc l u, ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, |G x m w-G x m v| ≤ L*|w-v|)
    (gaugeFaces : ∀ x, ∀ m ∈ Icc l u, F x m a ≤ 0 ∧ 0 ≤ F x m b)
    (massFaces : ∀ x, ∀ v ∈ Icc a b, G x l v ≤ 0 ∧ 0 ≤ G x u v)
    (transportF : ∀ m ∈ Icc l u, ∀ v ∈ Icc a b, Continuous fun x => F x m v)
    (transportG : ∀ m ∈ Icc l u, ∀ v ∈ Icc a b, Continuous fun x => G x m v) :
    ∃ μ β : ι → ℝ, Continuous μ ∧ Continuous β ∧ ∀ x,
      μ x ∈ Icc l u ∧ β x ∈ Icc a b ∧ F x (μ x) (β x) = 0 ∧ G x (μ x) (β x) = 0 ∧
      ∀ m ∈ Icc l u, ∀ v ∈ Icc a b, F x m v = 0 → G x m v = 0 → m = μ x ∧ v = β x := by
  choose μ hμ β hβ hzF hzG using fun x : ι =>
    coupled_zero hm hb (gauge x) (mass x) (gaugeFaces x) (massFaces x)
  have near (x : ι) : ContinuousAt μ x ∧ ContinuousAt β x := by
    have f0 := (transportF _ (hμ x) _ (hβ x)).continuousAt (x:=x)
    have g0 := (transportG _ (hμ x) _ (hβ x)).continuousAt (x:=x)
    have supb := (((f0.abs.const_mul ν).add (g0.abs.const_mul K)).div_const (κ*ν-K*L)).tendsto
    have supm := (((f0.abs.const_mul L).add (g0.abs.const_mul κ)).div_const (κ*ν-K*L)).tendsto
    have bounds (y : ι) := coupled_inverse (gauge y) (mass y) hK hL det (crossF y) (crossG y)
      (hμ x) (hμ y) (hβ x) (hβ y)
    simp only [hzF, hzG, zero_sub, abs_neg] at bounds
    constructor
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun y => (bounds y).2) ?_
      simpa [hzF, hzG] using supm
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun y => (bounds y).1) ?_
      simpa [hzF, hzG] using supb
  refine ⟨μ, β, continuous_iff_continuousAt.mpr (fun x => (near x).1),
    continuous_iff_continuousAt.mpr (fun x => (near x).2), ?_⟩
  intro x
  refine ⟨hμ x, hβ x, hzF x, hzG x, ?_⟩
  intro m hmi v hvi f0 g0
  have h := coupled_inverse (gauge x) (mass x) hK hL det (crossF x) (crossG x)
    (hμ x) hmi (hβ x) hvi
  simpa [f0,g0,hzF,hzG,abs_nonpos_iff,sub_eq_zero,and_comm] using h

end OctoberRecovery.Shooting
#print axioms OctoberRecovery.Shooting.coupled_inverse
#print axioms OctoberRecovery.Shooting.coupled_zero
#print axioms OctoberRecovery.Shooting.coupled_solve
