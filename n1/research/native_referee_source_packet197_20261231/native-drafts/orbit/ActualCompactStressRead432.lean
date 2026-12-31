import ActualLocalStressFlux432
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual compact shell charge continuity is a consequence of
pre-rotation separated smoothness, not a reconstructed point
operator or full rotation. The support is the actual compact
derivative shell disjoint from the word. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Paper Complex MeasureTheory Filter Flux.Bump Rotation.Boxes
open scoped Topology ContDiff BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {o : Ops V} {G : Points V} {k : ℕ}

private theorem actualConsContinuous :
    Continuous (fun z : (Fin k → Space) × Space => Fin.cons z.2 z.1) := by
  apply continuous_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa using (continuous_snd : Continuous
      (Prod.snd : (Fin k → Space) × Space → Space))
  | succ i => simpa using
      (continuous_apply i).comp (continuous_fst : Continuous
        (Prod.fst : (Fin k → Space) × Space → Fin k → Space))

/-- Actual compact disjoint shell and injective tuple admit a
compact product neighborhood on which every extra stress insertion
is still separated. -/
theorem actualCompactSeparatedNeighborhood
    (K : Set Space) (hK : IsCompact K) (x : Fin k → Space)
    (hx : Function.Injective x) (haway : ∀ i,x i∉K) :
    ∃ P : Set (Fin k → Space), IsCompact P ∧ P∈𝓝 x ∧
      ∀ y∈P, ∀ p∈K, Function.Injective (Fin.cons p y) := by
  let Q : Set (Fin k → Space) :=
    {y | Function.Injective y} ∩ ⋂ i : Fin k, {y | y i∉K}
  have hQ : IsOpen Q := by
    apply actual_open_config.inter
    apply isOpen_iInter_of_finite
    intro i
    exact hK.isClosed.isOpen_compl.preimage (continuous_apply i)
  have hxQ : x∈Q := ⟨hx,Set.mem_iInter.mpr haway⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hQ.mem_nhds hxQ)
  let P := Metric.closedBall x (r/2)
  refine ⟨P,isCompact_closedBall,Metric.closedBall_mem_nhds _ (half_pos hr),?_⟩
  intro y hy p hp
  have hyQ := hball (show y∈Metric.ball x r from
    lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr))
  apply Fin.cons_injective_iff.mpr
  refine ⟨?_,hyQ.1⟩
  rintro ⟨i,hi⟩
  exact (Set.mem_iInter.mp hyQ.2 i) (hi.symm ▸ hp)

/-- Uniform compact bound and dominated continuity for the
literal additional insertion weighted by one fixed shell profile.
No unheated point operators used. -/
theorem actualCompactInsertionContinuous
    (h : RightAngles o G) (x : Fin k → Space) (u : Fin k → V) (v : V)
    (hx : Function.Injective x) (s : Space → ℂ)
    (hs : Continuous s) (hsc : HasCompactSupport s)
    (haway : ∀ i,x i∉tsupport s) :
    ContinuousAt (fun y=>∫ p, s p*G (k+1) (Fin.cons p y) (Fin.cons v u)) x := by
  let K := tsupport s
  have hK : IsCompact K := hsc
  obtain ⟨P,hP,hPnear,hsep⟩ := actualCompactSeparatedNeighborhood K hK x hx haway
  let corr (z : (Fin k → Space)×Space) :=
    G (k+1) (Fin.cons z.2 z.1) (Fin.cons v u)
  have hcorr : ContinuousOn corr (P.prod K) :=
    (h.smooth _ (Fin.cons v u)).continuousOn.comp
      actualConsContinuous.continuousOn (fun z hz => hsep z.1 hz.1 z.2 hz.2)
  obtain ⟨C,hC⟩ := (hP.prod hK).bddAbove_image hcorr.norm
  let C' := max C 0
  let F (y : Fin k → Space) (p : Space) := s p*corr (y,p)
  have hbound : ∀ y∈P, ∀ p, ‖F y p‖≤C'*‖s p‖ := by
    intro y hy p
    by_cases hp : p∈K
    · have hh : ‖corr (y,p)‖≤C := hC (Set.mem_image_of_mem _ ⟨hy,hp⟩)
      rw [F,norm_mul]
      calc
        _ ≤ ‖s p‖*C' := mul_le_mul_of_nonneg_left
          (hh.trans (le_max_left _ _)) (norm_nonneg _)
        _ = _ := mul_comm _ _
    · have hp' : s p=0 := by
        by_contra hne
        exact hp (subset_tsupport _ hne)
      simp [F,hp']
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume := by
    filter_upwards [hPnear] with y hy
    have hcon : Continuous (F y) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      by_cases hp : p∈K
      · have hg : ContinuousAt (fun z=>G (k+1) z (Fin.cons v u))
            (Fin.cons p y) :=
          ((h.smooth _ (Fin.cons v u)).continuousOn _ (hsep y hy p hp)).continuousAt
            (actual_open_config.mem_nhds (hsep y hy p hp))
        have hm : ContinuousAt (fun p' : Space=>Fin.cons p' y) p :=
          actualConsContinuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
        exact hs.continuousAt.mul (hg.comp_of_eq hm rfl)
      · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with p' hp'
        have hs0 : s p'=0 := by
          by_contra hne
          exact hp' (subset_tsupport _ hne)
        simp [F,hs0]
    exact hcon.aestronglyMeasurable
  have hcont : ∀ᵐ p ∂volume, ContinuousAt (fun y=>F y p) x := by
    apply Eventually.of_forall
    intro p
    by_cases hp : p∈K
    · have hxP : x∈P := mem_of_mem_nhds hPnear
      have hg : ContinuousAt (fun z=>G (k+1) z (Fin.cons v u)) (Fin.cons p x) :=
        ((h.smooth _ (Fin.cons v u)).continuousOn _ (hsep x hxP p hp)).continuousAt
          (actual_open_config.mem_nhds (hsep x hxP p hp))
      have hm : ContinuousAt (fun y : Fin k → Space=>Fin.cons p y) x :=
        actualConsContinuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
      exact continuousAt_const.mul (hg.comp_of_eq hm rfl)
    · have hs0 : s p=0 := by
        by_contra hne
        exact hp (subset_tsupport _ hne)
      simp [F,hs0]
  exact continuousAt_of_dominated hmeas
    (hPnear.mono fun y hy=>Eventually.of_forall (hbound y hy))
    ((hs.integrable_of_hasCompactSupport hsc).norm.const_mul C') hcont

/-- Literal derivative and moment shell profiles have support away
from the fixed insertion neighborhoods: exact compactness and
continuity apply to each of the finitely many stress rows. -/
theorem actualMomentumChargeContinuous
    (h : RightAngles o G) (T : Fin 4 → Fin 4 → V)
    (x : Fin k → Space) (u : Fin k → V) (hx : Function.Injective x)
    (ν : Fin 4) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f)
    (hconst : ∀ j, ∃ a : ℝ, f =ᶠ[𝓝 (x j)] (fun _=>a)) :
    ContinuousAt (fun y=>charge f (stress G T y u ν)) x := by
  let s (μ : Fin 4) (p : Space) : ℂ := fderiv ℝ f p (EuclideanSpace.single μ 1)
  have hrow (μ : Fin 4) : Continuous (s μ) :=
    (Complex.ofRealCLM.continuous.comp
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hsupp (μ : Fin 4) : HasCompactSupport (s μ) := by
    have hh := hc.fderiv_apply ℝ (EuclideanSpace.single μ 1)
    rw [hasCompactSupport_iff_eventuallyEq] at hh ⊢
    filter_upwards [hh] with p hp
    simp [s,hp]
  have haway (μ : Fin 4) (j : Fin k) : x j∉tsupport (s μ) := by
    obtain ⟨a,ha⟩ := hconst j
    have hz : s μ =ᶠ[𝓝 (x j)] 0 := by
      filter_upwards [zero_near ha] with p hp
      simp [s,hp]
    intro hm
    have hfreq : ∃ᶠ p in 𝓝 (x j), s μ p≠0 :=
      mem_closure_iff_frequently.mp hm
    exact hfreq (hz.mono fun _ h=>by simp [h])
  have hterm (μ : Fin 4) : ContinuousAt
      (fun y=>∫ p,s μ p*G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) u)) x :=
    actualCompactInsertionContinuous h x u (T μ ν) hx (s μ) (hrow μ) (hsupp μ) (haway μ)
  have he : (fun y=>charge f (stress G T y u ν)) =ᶠ[𝓝 x]
      (fun y=>-(∑ μ, ∫ p,s μ p*G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) u))) := by
    -- For a whole small compact separated neighborhood the sum of
    -- the four integrals may be interchanged. The same derivative
    -- profiles and point continuity supply absolute integrability.
    -- This source is the finite compact Fubini already in the
    -- physical local source; only this equality is needed here.
    have hn : ∀ᶠ y in 𝓝 x, Function.Injective y ∧
        ∀ μ j, y j∉tsupport (s μ) := by
      have hc' : ∀ᶠ y in 𝓝 x, Function.Injective y :=
        actual_open_config.mem_nhds hx
      have ha : ∀ᶠ y in 𝓝 x, ∀ μ j, y j∉tsupport (s μ) := by
        apply eventually_all.mpr
        intro μ
        apply eventually_all.mpr
        intro j
        exact (continuous_apply j).continuousAt
          ((isClosed_tsupport (s μ)).isOpen_compl.mem_nhds (haway μ j))
      exact hc'.and ha
    filter_upwards [hn] with y hy
    have hi (μ : Fin 4) : Integrable (fun p=>s μ p*
        G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) u)) := by
      have hh : Continuous (fun p=>s μ p*
          G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) u)) := by
        apply continuous_iff_continuousAt.mpr
        intro p
        by_cases hp : p∈tsupport (s μ)
        · have hp' : p∉Set.range y := by
            rintro ⟨j,rfl⟩
            exact hy.2 μ j hp
          exact (hrow μ).continuousAt.mul
            (stress_smooth h hy.1 ν μ p hp').continuousAt
        · have hz : (fun p=>s μ p*
              G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) u)) =ᶠ[𝓝 p] 0 := by
            filter_upwards [(isClosed_tsupport (s μ)).isOpen_compl.mem_nhds hp] with z hz
            have h0 : s μ z=0 := by
              by_contra hne
              exact hz (subset_tsupport _ hne)
            simp [h0]
          exact continuousAt_const.congr_of_eventuallyEq hz
      exact hh.integrable_of_hasCompactSupport (hsupp μ).mul_right
    unfold charge density
    rw [integral_finsetSum _ (fun μ _ => by
      simpa [s,stress,Complex.real_smul] using hi μ)]
    simp [s,stress,Complex.real_smul]
  have hsum (a : Finset (Fin 4)) : ContinuousAt
      (fun y=>∑ μ ∈ a, ∫ p,s μ p*G (k+1) (Fin.cons p y)
        (Fin.cons (T μ ν) u)) x := by
    induction a using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x:=x) (y:=(0:ℂ)))
    | insert μ a hm ih =>
      simpa only [Finset.sum_insert hm] using (hterm μ).add ih
  exact (hsum Finset.univ).neg.congr_of_eventuallyEq he

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualCompactSeparatedNeighborhood
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualCompactInsertionContinuous
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualMomentumChargeContinuous
