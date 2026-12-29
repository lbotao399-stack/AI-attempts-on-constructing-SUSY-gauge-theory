import BoostChain
import UniformOrbit
import UniformParameter

/-!
# A small boost changes all the entries for one fixed pair by little
-/
noncomputable section
open TopologicalSpace Set Filter Topology
open scoped InnerProductSpace
namespace XuGap

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L] [SeparableSpace L]
    (A : LorentzAction S L)

include A in
theorem LorentzAction.uniform_boost (v w : H) (n : Spatial) (hn : ‖n‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1:ℝ), ∀ x, dist ⟪v,S.U (rapidityMap n u x) w⟫_ℂ ⟪v,S.U x w⟫_ℂ < ε := by
  let T (a : ℝ) := rapidityMap n (Real.exp a)
  let F (a : ℝ) (x : FourMomentum) := ⟪v,S.U (T a x) w⟫_ℂ
  let G (i : ℕ) (x : FourMomentum) :=
    ⟪(A.motion (denseSeq L i)).W v,S.U x ((A.motion (denseSeq L i)).W w)⟫_ℂ
  have cont (x) : Continuous fun a => F a x :=
    continuous_const.inner ((S.U_strong w).comp (boost_continuous n x))
  have product (a b x) : F a (T b x) = F (a+b) x := by
    simp only [F,T,boost_product n hn,Real.exp_add]
  have dense (a) (δ : ℝ) (h : 0 < δ) : ∃ i, ∀ x, dist (F a x) (G i x) ≤ δ := by
    obtain ⟨g,hg⟩ := A.boost n hn _ (Real.exp_pos a)
    obtain ⟨i,hi⟩ := A.countable_approx v w g h
    refine ⟨i,fun x => ?_⟩
    have lift := (A.motion g).conjugate (x := x) (y := T a x)
      (fun p => by rw [hg]; exact rapidityMap_wave n (Real.exp a) x p) w
    specialize hi x
    rw [lift, LinearIsometryEquiv.inner_map_map] at hi
    exact hi
  have lim : Tendsto Real.log (𝓝 1) (𝓝 0) := by
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto
  filter_upwards [lim.eventually (uniform_parameter F T G cont product dense hε),
    eventually_gt_nhds zero_lt_one] with u hu hpos x
  simpa only [F,T,Real.exp_log hpos,Real.exp_zero,rapidity_one] using hu x

#print axioms XuGap.LorentzAction.uniform_boost
end XuGap
