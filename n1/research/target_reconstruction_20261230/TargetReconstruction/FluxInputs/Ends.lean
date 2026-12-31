import TargetReconstruction.FluxInputs.EndsBack
import TargetReconstruction.FluxInputs.EndsMean
import TargetReconstruction.FluxInputs.EndsParity

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

variable {Ω : T.domain} {h : ℕ → Test} {J : V}

/-- The vacuum current tends weakly to zero against every word. -/
theorem weak_word (M : MeanOddNode) (W : Wightman o T) (reg : Regular T)
    (hh : IsChargeSequence h) (hΩ : (Ω : T.H) = T.vacuum)
    (hx : Estimate T (fun R => T.field J (h R) Ω)) (w : Word V) :
    Tendsto (fun R => ⟪T.word w Ω,T.field J (h R) Ω⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨k,p,rfl⟩ : ∃ (k : ℕ) (p : Fin k → V × Test), w = List.ofFn p :=
    ⟨_, _, (List.ofFn_get w).symm⟩
  let f := fun i => (p i).2
  refine homogeneous W Ω f (weak T (fun R => T.field J (h R) Ω)) ?_ (fun i => (p i).1)
  intro v e he
  rcases signs e (fun i => (he i).1) with a|a
  · apply even_weak hx
    rw [rotated W hΩ v f e (fun i => (he i).2),a,one_smul]
  have l := ((cost_lim W reg hΩ hx v f).add
    (mean_pair M W reg hΩ hx v f e he a)).sub
      (fast_pair W reg J hh (List.ofFn fun i => (v i,f i)) Ω Ω)
  simp only [sub_add_cancel,sub_sub_cancel,add_zero,sub_zero] at l
  exact l

/-- The formal adjoint of a word preserves the span of vacuum words. -/
theorem adjoint_mem (o : Ops V) (w : Word V) (ψ : T.domain) (hψ : ψ ∈ T.words Set.univ) :
    T.word (SectorIdentity.dagger o w) ψ ∈ T.words Set.univ := by
  generalize SectorIdentity.dagger o w = u
  induction u with
  | nil => exact hψ
  | cons e u ih => exact Algebra.field_mem _ _ _ ih

/-- After telescoping, the term with the current on the vacuum disappears. -/
theorem remainder (M : MeanOddNode) (W : Wightman o T) (reg : Regular T)
    (hh : IsChargeSequence h) (hΩ : (Ω : T.H) = T.vacuum)
    (hx : Estimate T (fun R => T.field J (h R) Ω)) (ψ : T.domain)
    (hψ : ψ ∈ T.words Set.univ) (w : Word V) :
    Tendsto (fun R => ⟪ψ,T.word (clip R w) (T.field J (h R) Ω)⟫_ℂ) atTop (𝓝 0) := by
  have sub : T.words Set.univ ≤ weak T (fun R => T.field J (h R) Ω) := by
    apply Submodule.span_le.mpr
    rintro x ⟨u,χ,hχ,_,rfl⟩
    obtain rfl : χ = Ω := Subtype.ext (hχ.trans hΩ.symm)
    exact weak_word M W reg hh hΩ hx u
  have l : Tendsto (fun R => ⟪T.word (SectorIdentity.dagger o w) ψ, T.field J (h R) Ω⟫_ℂ)
      atTop (𝓝 0) := sub (adjoint_mem o w ψ hψ)
  have a := (fast_pair W reg J hh (SectorIdentity.dagger o w) ψ Ω).add l
  simp only [sub_add_cancel,add_zero] at a
  refine a.congr fun R => ?_
  rw [← dagger_clip]
  simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ)
    (SectorIdentity.adjoint_word W (clip R w) (T.field J (h R) Ω) ψ).symm

omit [AddCommGroup V] [Module ℂ V] in
/-- Taking conjugates transfers a vanishing pairing to the opposite order. -/
theorem reverse_lim {u v : ℕ → T.domain}
    (h : Tendsto (fun R => ⟪u R,v R⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun R => ⟪v R,u R⟫_ℂ) atTop (𝓝 0) := by
  have c : Continuous (conj : ℂ → ℂ) := Complex.conjCLE.continuous
  simpa only [comp_def,inner_conj_symm,map_zero] using ((c.tendsto 0).comp h)

/-- Removing the truncation before the charge costs a vanishing error by adjointness. -/
theorem unclip (W : Wightman o T) (reg : Regular T) (J : V) (hh : IsChargeSequence h)
    (w : Word V) (Ω ψ : T.domain) :
    Tendsto (fun R => ⟪ψ,T.field J (h R) (T.word (clip R w) Ω)⟫_ℂ -
      ⟪ψ,T.field J (h R) (T.word w Ω)⟫_ℂ) atTop (𝓝 0) := by
  have a := fast_pair W reg (o.star J) hh w Ω ψ
  simp only [← inner_sub_left] at a
  have b := reverse_lim (T := T) (u := fun R => T.word (clip R w) Ω - T.word w Ω)
    (v := fun R => T.field (o.star J) (h R) ψ) a
  refine b.congr fun R => ?_
  rw [inner_sub_right]
  exact congrArg₂ (· - ·) (Algebra.adj W J (h R) (h R) (real_seq hh R) _ _)
    (Algebra.adj W J (h R) (h R) (real_seq hh R) _ _)

end
end TargetReconstruction.Flux.Ends

namespace TargetReconstruction.Flux
open Ends Filter Paper
open scoped Topology InnerProductSpace

/-- The current converges to the variation in every matrix element between words. -/
theorem chargeNode_of : AdjointCommuteNode → NormNode → MeanOddNode → ChargeNode := by
  intro _ N M V _ _ o T W reg J D hJ hc h0 h hh Ω hΩ ψ hψ w
  have hx := estimate N W reg hJ hc h0 hh hΩ J (Or.inl rfl)
  have l := (((tendsto_const_nhds (x := ψ)).inner (𝕜 := ℂ) (vary_lim W reg D Ω w)).add
    (remainder M W reg hh hΩ hx ψ hψ (turn o w))).sub (unclip W reg J hh w Ω ψ)
  rw [add_zero,sub_zero] at l
  refine l.congr' ?_
  filter_upwards [telescope hc hh Ω] with R hR
  rw [hR w,inner_add_right,sub_sub_cancel]
  rfl

/-- Pairing the charge limit with the vacuum gives the Ward identity by the adjoint estimate. -/
theorem vanishesNode_of :
    AdjointCommuteNode → AdjointNumberNode → NormNode → MeanOddNode → VanishesNode := by
  intro A _ N M V _ _ o T W reg J D hJ _ hc h0 w Ω hΩ
  obtain ⟨h,hh⟩ := exists_seq
  have mem : Ω ∈ T.words Set.univ := Submodule.subset_span ⟨[],Ω,hΩ,fun _ _ => trivial,rfl⟩
  have l := chargeNode_of A N M V o T W reg J D hJ hc h0 h hh Ω hΩ Ω mem w
  have hx := estimate N W reg hJ hc h0 hh hΩ (o.star J) (Or.inr rfl)
  have a := weak_word M W reg hh hΩ hx w
  rw [← hΩ]
  refine tendsto_nhds_unique l ?_
  refine (reverse_lim (T := T) (u := fun _ => T.word w Ω)
    (v := fun R => T.field (o.star J) (h R) Ω) a).congr fun R => ?_
  exact Algebra.adj W J (h R) (h R) (real_seq hh R) _ _

end TargetReconstruction.Flux
