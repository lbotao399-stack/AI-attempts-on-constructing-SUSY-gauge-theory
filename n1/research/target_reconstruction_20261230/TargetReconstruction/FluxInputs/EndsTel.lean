import TargetReconstruction.FluxInputs.EndsCut
import TargetReconstruction.FluxInputs.EndsProfile
import TargetReconstruction.WardInputs.RealTube
import TargetReconstruction.Identities.Words
import TargetReconstruction.Identities.Continuity

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

/-- Every charge sequence eventually covers the auxiliary support ball. -/
theorem covers {h : ℕ → Test} (hh : IsChargeSequence h) :
    ∀ᶠ R in atTop, ∃ τ r, 0 ≤ τ ∧ τ + 2 * (2 * len R) < r ∧ IsProfile τ r (h R) := by
  obtain ⟨t,b,ht,hi,hb,cb,e⟩ := hh
  obtain ⟨τ,hτ⟩ := ht.isCompact.isBounded.subset_closedBall (0:ℝ)
  obtain ⟨δ,hd,bd⟩ := Metric.mem_nhds_iff.mp hb
  filter_upwards [len_top.eventually (eventually_gt_atTop ((|τ|+4)/δ)),
    len_top.eventually (eventually_ge_atTop 2)] with R hR u
  have hr := rad_pos R
  have l := len_one R
  have p := len_pos R
  refine ⟨|τ|,δ * rad R / 2,abs_nonneg _,?_,t,(fun a => b fun i => a i / rad R),?_,hi,
    ?_,scaledCompact cb hr,e R⟩
  · have a := (div_lt_iff₀ hd).mp hR
    have b : len R ^ 2 * 2 ≤ rad R := by
      rw [← len_pow]
      calc
        _ ≤ len R ^ 2 * len R := by gcongr
        _ = len R ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ l (by decide)
    nlinarith [mul_le_mul_of_nonneg_left b hd.le,mul_lt_mul_of_pos_right a p,
      mul_le_mul_of_nonneg_left l (abs_nonneg τ)]
  · intro s hs
    by_contra hn
    have a := hτ (subset_tsupport _ hn)
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at a
    exact hs.not_ge (a.trans (le_abs_self _))
  intro y hy
  apply bd
  rw [Metric.mem_ball,dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ δ / 2 by positivity)).mpr ?_) (by linarith)
  intro i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  have h1 := (Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hy
  rw [div_mul_eq_mul_div]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact h1)

/-- Truncate each test of a word at the same length. -/
def clip (R : ℕ) (w : Word V) : Word V := w.map fun e => (e.1,trunc R e.2)

/-- The parity operator acts on all labels in the word. -/
def turn (o : Ops V) (w : Word V) : Word V := w.map fun e => (o.par e.1,e.2)

/-- The charge telescopes across the truncated word. -/
theorem telescope {J : V} (hc : Commutes o T J D) {h : ℕ → Test} (hh : IsChargeSequence h)
    (Ω : T.domain) : ∀ᶠ R in atTop, ∀ w : Word V,
    T.field J (h R) (T.word (clip R w) Ω) =
      T.vary o D (clip R w) Ω + T.word (clip R (turn o w)) (T.field J (h R) Ω) := by
  filter_upwards [covers hh] with R hR
  obtain ⟨τ,r,ht,lt,hp⟩ := hR
  intro w
  induction w with
  | nil => simp [clip,turn,Theory.word,Theory.vary]
  | cons e w ih =>
    have a := hc τ _ r _ _ ht (mul_nonneg (by norm_num) (len_pos R).le) lt hp
      (trunc_support R e.2) e.1 (T.word (clip R w) Ω)
    change T.field J (h R) (T.field e.1 (trunc R e.2) (T.word (clip R w) Ω)) =
      T.vary o D ((e.1,trunc R e.2)::clip R w) Ω +
      T.field (o.par e.1) (trunc R e.2) (T.word (clip R (turn o w)) (T.field J (h R) Ω))
    rw [Theory.vary,sub_eq_iff_eq_add.mp a,ih,map_add,add_assoc]

/-- Varying truncated words converges by joint continuity of words. -/
theorem vary_lim (W : Wightman o T) (reg : Regular T) (D : Module.End ℂ V)
    (Ω : T.domain) (w : Word V) :
    Tendsto (fun R => T.vary o D (clip R w) Ω) atTop (𝓝 (T.vary o D w Ω)) := by
  obtain ⟨k,p,rfl⟩ : ∃ (k : ℕ) (p : Fin k → V × Test), w = List.ofFn p :=
    ⟨_, _, (List.ofFn_get w).symm⟩
  let v := fun i => (p i).1
  let f := fun i => (p i).2
  have ht : Tendsto (fun R i => trunc R (f i)) atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun i => trunc_lim _
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    ((SectorIdentity.continuous_word W reg Ω (Ward.Real.varied o D v i)
      (fun j (g : Fin k → Test) => g j) continuous_apply).tendsto f).comp ht
  simp only [clip,List.map_ofFn,comp_def]
  change Tendsto (fun R => T.vary o D (List.ofFn fun i => (v i,trunc R (f i))) Ω)
    atTop (𝓝 (T.vary o D (List.ofFn fun i => (v i,f i)) Ω))
  simp only [Ward.Real.vary_sum]
  exact h

end
end TargetReconstruction.Flux.Ends

namespace TargetReconstruction.Flux
open Ends Filter Paper

/-- The truncated variations are differences of words in the indicated submodule. -/
theorem insideNode : InsideNode := by
  intro V _ _ o T W reg J D hc M hJ hM Ω hΩ w hw s hs
  obtain ⟨h,hh⟩ := exists_seq
  obtain ⟨R,he,lt⟩ := ((telescope hc hh Ω).and
    ((Metric.tendsto_nhds.mp (vary_lim W reg D Ω w)) s hs)).exists
  refine ⟨T.vary o D (clip R w) Ω,?_,?_⟩
  · rw [eq_sub_of_add_eq (he w).symm]
    apply Submodule.sub_mem
    · refine Submodule.subset_span ⟨(J,h R)::clip R w,Ω,hΩ,?_,rfl⟩
      simp only [clip,List.forall_mem_cons,List.forall_mem_map]
      exact ⟨hJ,hw⟩
    · rw [show T.field J (h R) Ω = T.word [(J,h R)] Ω from rfl,← SectorIdentity.append_word]
      refine Submodule.subset_span ⟨_,Ω,hΩ,?_,rfl⟩
      simp only [clip,turn,List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton]
      exact ⟨fun e he => hM _ (hw e he),hJ⟩
  · rw [norm_sub_rev]
    rw [dist_eq_norm] at lt
    exact lt

end TargetReconstruction.Flux
