import H1Sampling.WallRead

/-! The tolerance and all four labels may have different witnessing
radii. No uniform modulus in the word vectors is needed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

def smallCofinal (b : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, ‖b n‖ < ε

theorem cofinal_zero {b : ℕ → ℂ} {y : ℂ} (hb : smallCofinal b)
    (ht : Tendsto b atTop (𝓝 y)) : y = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.norm.eventually (lt_mem_nhds (half_lt_self hp)))
  obtain ⟨n,hng,hnl⟩ := hb _ (half_pos hp) N
  exact (not_lt.mpr (hN n hng).le) hnl

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

def readsAt (C : MultipletChart Z F) (U : SpinStress V) (z : ℕ → Momentum) (a : ι)
    (j : HookIdx) (u v : J.resolution.smooth) : Prop :=
  ∀ i, smallCofinal (fun n => errorRead C U a (localSample (z i) n) j n u v)

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) {U : SpinStress V}
    (he : ∀ x y, SingleParity F false (U x y)) (hd : F.stressConserved U)

include P he hd in
theorem recover_read {z : ℕ → Momentum} (hz : DenseRange z) {a : ι} {j : HookIdx}
    {u v : J.resolution.smooth} (data : readsAt C U z a j u v)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) {s t : ℝ} (hk : tsupport g ⊆ localCone s)
    (hs : s < t) (ht : 1 ≤ t) : errorRead C U a g j t u v = 0 := by
  obtain ⟨f,hf,rep⟩ := read_density C U a j ht u v
  have center (i : ℕ) (hi : coneSize (z i) < t) : f (z i) = 0 := by
    obtain ⟨r,h1,h2⟩ := exists_between hi
    have hzero : Complex.I * f (z i) = 0 := by
      apply cofinal_zero (data i)
      refine ((localSample_limit (z i) hf).const_mul Complex.I).congr' ?_
      filter_upwards [localSample_inside h1,
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hkn hn
      have hc := localSample_compact (z i) n
      rw [← rep _ hc,errorRead_eq,errorRead_eq,local_stability P he hd ht h2 hn a hc hkn]
    exact (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  rw [rep g hg]
  have vanish : (fun x => g x * f x) = fun _ => (0 : ℂ) := by
    funext x
    by_cases h : g x = 0
    · rw [h,zero_mul]
    have hm : coneSize x ≤ s := hk (subset_tsupport g h)
    rw [dense_cone_test hz hf center x (hm.trans_lt hs),mul_zero]
  rw [vanish,integral_zero,mul_zero]

include P in
theorem samples_of_translation (h : C.translationLimit U)
    (h₁ : ∀ x y, SingleParity F false (U x y)) (h₂ : F.stressConserved U)
    (z : ℕ → Momentum) (a : ι) (j : HookIdx) (u v : J.resolution.smooth) :
    readsAt C U z a j u v := by
  let w : StressNormalization C U := ⟨h₁,h₂,h⟩
  intro i ε hε N
  let r := coneSize (z i) + 1
  obtain ⟨n,hn,hk,ht,hr⟩ := ((eventually_ge_atTop N).and
    ((localSample_inside (show coneSize (z i) < r by dsimp [r]; linarith)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r))))).exists
  refine ⟨n,hn,?_⟩
  change ‖errorRead C U a (localSample (z i) n) j n u v‖ < ε
  rw [errorRead_eq,w.exact_charge P (localSample_compact _ _) hk hr ht a j,sub_self,norm_zero]
  exact hε

#print axioms XuGap.NativeSchwartz.smallCofinal
#print axioms XuGap.NativeSchwartz.cofinal_zero
#print axioms XuGap.NativeSchwartz.readsAt
#print axioms XuGap.NativeSchwartz.recover_read
#print axioms XuGap.NativeSchwartz.samples_of_translation

end XuGap.NativeSchwartz
