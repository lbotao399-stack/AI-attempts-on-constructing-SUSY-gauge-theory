import EnergyPair.Panel

/-!
# Finite tests with changing scalar entries

A cofinal success for each finite pair and each positive slack is enough.
No bound on the rate of convergence across different tests is assumed.
-/
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

variable {W I : Type*} {L : Filter I}

theorem finite_matrix_limit {F : I → W → W → ℂ} {A : W → W → ℂ}
    (h : ∀ x y, Tendsto (fun i => F i x y) L (𝓝 (A x y))) (a c : W →₀ ℂ) :
    Tendsto (fun i => testMatrix (F i) a c) L (𝓝 (testMatrix A a c)) := by
  exact tendsto_finset_sum _ fun x _ =>
    (tendsto_finset_sum _ fun y _ => (h x y).const_mul _).const_mul _

theorem often_iff [L.NeBot] {A B : I → ℝ} {u v : ℝ}
    (ha : Tendsto A L (𝓝 u)) (hb : Tendsto B L (𝓝 v)) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ i in L, A i ≤ B i + ε) ↔ u ≤ v := by
  have lim := ha.sub hb
  constructor
  · intro h
    by_contra! hn
    obtain ⟨ε,hε,he⟩ := exists_between (sub_pos.mpr hn)
    have hil : u - v ≤ ε := le_of_tendsto_of_frequently lim
      ((h ε hε).mono fun i hi => sub_le_iff_le_add'.mpr hi)
    exact (not_le_of_gt he) hil
  · intro huv ε he
    have w := lim.eventually (gt_mem_nhds (by linarith : u-v < ε))
    exact (w.mono fun i hi => sub_le_iff_le_add'.mp (le_of_lt hi)).frequently

def measuredBounds (M G : ℕ → W → W → ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ a c : W →₀ ℂ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
    ‖testMatrix (M n) a c‖^2 ≤
      b^2 * (testMatrix (G n) a a).re * (testMatrix (G n) c c).re + ε

theorem varying_iff {M G : ℕ → W → W → ℂ} {A : W → W → ℂ}
    (lim : ∀ x y, Tendsto (fun n => M n x y) atTop (𝓝 (A x y)))
    {cost : (W →₀ ℂ) → ℝ}
    (g : ∀ a : W →₀ ℂ, Tendsto (fun n => (testMatrix (G n) a a).re) atTop (𝓝 (cost a)))
    (b : ℝ) : measuredBounds M G b ↔ finiteBounds A G b := by
  unfold measuredBounds finiteBounds
  refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun c => ?_
  have h := ((g a).const_mul (b^2)).mul (g c)
  exact (often_iff ((finite_matrix_limit lim a c).norm.pow 2) h).trans (slack_iff h).symm

/-- First hold the chosen finite test and time approximation fixed.
Late regulator indices may depend on both. -/
theorem regulator_test [L.NeBot] {M G : ℕ → W → W → ℂ}
    {N Q : ℕ → I → W → W → ℂ}
    (hm : ∀ n x y, Tendsto (fun i => N n i x y) L (𝓝 (M n x y)))
    (hg : ∀ n x y, Tendsto (fun i => Q n i x y) L (𝓝 (G n x y)))
    {b : ℝ} (hb : 0 ≤ b)
    (test : ∀ a c : W →₀ ℂ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ᶠ i in L,
      ‖testMatrix (N n i) a c‖^2 ≤
        b^2 * (testMatrix (Q n i) a a).re * (testMatrix (Q n i) c c).re + ε) :
    measuredBounds M G b := by
  refine ⟨hb,fun a c ε he => (test a c ε he).mono fun n hn => ?_⟩
  have val := (finite_matrix_limit (hm n) a c).norm.pow 2
  have left := (Complex.continuous_re.tendsto _).comp (finite_matrix_limit (hg n) a a)
  have right := (Complex.continuous_re.tendsto _).comp (finite_matrix_limit (hg n) c c)
  exact sub_le_iff_le_add'.mp (le_of_tendsto_of_frequently
    (val.sub ((left.const_mul (b^2)).mul right))
    (hn.mono fun i hi => sub_le_iff_le_add'.mpr hi))

#print axioms XuGap.EnergyPair.finite_matrix_limit
#print axioms XuGap.EnergyPair.often_iff
#print axioms XuGap.EnergyPair.measuredBounds
#print axioms XuGap.EnergyPair.varying_iff
#print axioms XuGap.EnergyPair.regulator_test

end XuGap.EnergyPair
