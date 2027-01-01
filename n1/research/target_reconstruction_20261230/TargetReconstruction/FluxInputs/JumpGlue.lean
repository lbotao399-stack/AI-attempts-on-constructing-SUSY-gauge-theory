import TargetReconstruction.FluxInputs.JumpGeometry
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

variable {i : Fin k} {u : Fin k → V} {J : V}

def joined (o : Ops V) (T : Theory V) (J : V) (i : Fin k) (u : Fin k → V)
    (q : Q k) (ξ : X) : ℂ :=
  if 0 < gap i q then leftOf T J i u q.1 (ev ξ q.2)
  else if gap i q < 0 then rightOf o T J i u q.1 (ev ξ q.2)
  else limUnder (𝓝[>] (0:ℝ)) fun t => leftOf T J i u q.1 (ev ξ (q.2 + t))

def Good (o : Ops V) (T : Theory V) (J : V) (i : Fin k) (u : Fin k → V)
    (w : Q k × X) : Prop :=
  ∃ N : Set (Q k × X), IsOpen N ∧ w ∈ N ∧ ∃ E : Q k × X → ℂ,
    ContinuousOn E N ∧ (∀ v ∈ N, DifferentiableAt ℂ (fun q => E (q,v.2)) v.1) ∧
    ∀ v ∈ N, Flat i v.1 → joined o T J i u v.1 v.2 = E v

/-- Existence of the local continuation is an open condition. -/
theorem good_open : IsOpen {w | Good o T J i u w} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro w ⟨N,hN,hw,h⟩
  exact mem_of_superset (hN.mem_nhds hw) fun v hv => ⟨N,hN,hv,h⟩

def pair (w : Q k × X) : P k × Z := (w.1.1, ev w.2 w.1.2)

/-- The insertion arguments depend continuously on the space and time variables. -/
theorem pair_cont : Continuous (pair (k:=k)) :=
  (continuous_fst.fst).prodMk (ev_cont.comp (continuous_snd.prodMk continuous_fst.snd))

/-- The insertion arguments depend holomorphically on complex positions and time. -/
theorem pair_diff (ξ : X) : Differentiable ℂ (fun q : Q k => pair (q,ξ)) :=
  differentiable_fst.prodMk ((ev_diff ξ).comp differentiable_snd)

variable {q : Q k} {ξ : X}

/-- An extension on a neighbourhood determines the value at equality by a one-sided limit. -/
theorem good_wall (hr : Room i q)
    {N : Set (P k × Z)} {E : P k × Z → ℂ} (ho : IsOpen N) (hm : pair (q,ξ) ∈ N)
    (hd : DifferentiableOn ℂ E N)
    (hl : ∀ v ∈ N, ins i.castSucc v.2 v.1 ∈ tube (k+1) → E v = leftOf T J i u v.1 v.2)
    (hu : ∀ v ∈ N, ins i.succ v.2 v.1 ∈ tube (k+1) → E v = rightOf o T J i u v.1 v.2) :
    Good o T J i u (q,ξ) := by
  refine ⟨(pair ⁻¹' N) ∩ (Prod.fst ⁻¹' {p | Room i p}),
    (ho.preimage pair_cont).inter ((room_open i).preimage continuous_fst),
    ⟨hm,hr⟩, E ∘ pair, hd.continuousOn.comp pair_cont.continuousOn (fun _ h => h.1),
    fun v hv => by
      have d := (hd.differentiableAt (ho.mem_nhds hv.1)).comp v.1 (pair_diff v.2 v.1)
      exact d, ?_⟩
  rintro ⟨p,x⟩ ⟨hp,h⟩ hf
  change Room i p at h
  change pair (p,x) ∈ N at hp
  change Flat i p at hf
  change joined o T J i u p x = E (pair (p,x))
  unfold joined
  split
  · exact (hl _ hp ((orders h hf x).1 ‹_›)).symm
  split
  · exact (hu _ hp ((orders h hf x).2 ‹_›)).symm
  have g : gap i p = 0 := le_antisymm (le_of_not_gt ‹¬0 < gap i p›) (le_of_not_gt ‹¬gap i p < 0›)
  let f : ℝ → Q k := fun t => (p.1,p.2+t)
  have tf : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    have c : Continuous f := by unfold f; fun_prop
    simpa [f] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have tp := pair_cont.continuousAt.tendsto.comp (tf.prodMk_nhds (tendsto_const_nhds (x:=x)))
  apply Tendsto.limUnder_eq
  refine ((hd.continuousOn.continuousAt (ho.mem_nhds hp)).tendsto.comp tp).congr' ?_
  filter_upwards [tf.eventually ((room_open i).eventually_mem h),
    tp.eventually (ho.eventually_mem hp), self_mem_nhdsWithin] with t ht hn hpos
  have e : 0 < gap i (f t) := by
    change 0 < t at hpos
    simp only [gap, f, add_re, ofReal_re] at g ⊢
    linarith
  exact hl _ hn ((orders (q:=f t) ht hf x).1 e)

/-- Inserting one point is a holomorphic operation. -/
theorem insert_diff (j : Fin (k+1)) :
    Differentiable ℂ (fun v : P k × Z => ins j v.2 v.1) := by
  apply differentiable_pi.mpr
  intro n
  rcases Fin.eq_self_or_eq_succAbove j n with rfl|⟨m,rfl⟩ <;>
    simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] <;> fun_prop

/-- Away from the wall the original order supplies the local extension. -/
theorem good_off (W : Wightman o T) (hr : Room i q) (hf : Flat i q)
    (h : gap i q ≠ 0) (ξ : X) : Good o T J i u (q,ξ) := by
  have c : Continuous fun w : Q k × X => gap i w.1 := by unfold gap; fun_prop
  have make (j : Fin (k+1)) (v : Fin (k+1) → V)
      (hm : ins j (ev ξ q.2) q.1 ∈ tube (k+1))
      (he : ∀ᶠ w : Q k × X in 𝓝 (q,ξ), joined o T J i u w.1 w.2 =
        T.continued v (ins j (pair w).2 (pair w).1)) : Good o T J i u (q,ξ) := by
    let f : P k × Z → P (k+1) := fun r => ins j r.2 r.1
    have d : Differentiable ℂ f := insert_diff j
    obtain ⟨U,hU,ho,hw⟩ := mem_nhds_iff.mp he
    refine ⟨U ∩ (f ∘ pair ⁻¹' tube (k+1)), ho.inter (Wick.isOpen_tube.preimage
      (d.continuous.comp pair_cont)), ⟨hw,hm⟩, T.continued v ∘ f ∘ pair,
      (W.analytic v).continuousOn.comp (d.continuous.comp pair_cont).continuousOn (fun _ a => a.2),
      fun w a => ?_, fun _ a _ => hU a.1⟩
    have b := (d _).comp w.1 (pair_diff w.2 w.1)
    have e := ((W.analytic v).differentiableAt (Wick.isOpen_tube.mem_nhds a.2)).comp w.1 b
    exact e
  rcases h.lt_or_gt with h|h
  · apply make i.succ (ins i.succ J (update u i (o.par (u i)))) ((orders hr hf ξ).2 h)
    filter_upwards [(isOpen_lt c continuous_const).eventually_mem (show gap i q < 0 from h)]
      with w hw
    change gap i w.1 < 0 at hw
    rw [joined, if_neg hw.not_gt, if_pos hw]
    rfl
  · apply make i.castSucc (ins i.castSucc J u) ((orders hr hf ξ).1 h)
    filter_upwards [(isOpen_lt continuous_const c).eventually_mem (show 0 < gap i q from h)]
      with w hw
    change 0 < gap i w.1 at hw
    rw [joined, if_pos hw]
    rfl

end TargetReconstruction.Flux.Jump
end
