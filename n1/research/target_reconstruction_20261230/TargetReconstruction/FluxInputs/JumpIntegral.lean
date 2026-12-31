import TargetReconstruction.FluxInputs.JumpGlue
import TargetReconstruction.FluxInputs.JumpPath
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

variable {i : Fin k} {u : Fin k → V} {J : V} {p : P k} {s : ℝ} {y : Space}

/-- A continuous family of flat arguments gives a continuous evaluation. -/
theorem joined_cont {A : Type} [TopologicalSpace A] {a : A} {f : A → Q k} {g : A → X}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ b, Flat i (f b))
    (h : Good o T J i u (f a,g a)) :
    ContinuousAt (fun b => joined o T J i u (f b) (g b)) a := by
  obtain ⟨N,ho,hm,E,c,_,eq⟩ := h
  have t := (hf.prodMk hg).continuousAt (x:=a)
  have e : ContinuousAt (fun x => E (f x,g x)) a := (c.continuousAt (ho.mem_nhds hm)).tendsto.comp t.tendsto
  apply e.congr
  filter_upwards [t (ho.mem_nhds hm)] with b hb
  exact (eq _ hb (he b)).symm

def valAt (o : Ops V) (T : Theory V) (J : V) (i : Fin k) (u : Fin k → V)
    (p : P k) (s : ℝ) (z : ℂ) (x : ℝ × X) : ℂ :=
  joined o T J i u (curve p s x.1 z) x.2

def total (o : Ops V) (T : Theory V) (J : V) (i : Fin k) (u : Fin k → V)
    (p : P k) (s : ℝ) (l : ℝ → ℝ) (b : X → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ × X, (l x.1 : ℂ) * (b x.2 : ℂ) * valAt o T J i u p s z x

def slice (o : Ops V) (T : Theory V) (J : V) (i : Fin k) (u : Fin k → V)
    (p : P k) (s : ℝ) (b : X → ℝ) (t : ℝ) : ℂ :=
  ∫ ξ : X, (b ξ : ℂ) * valAt o T J i u p s I (t,ξ)

variable {l : ℝ → ℝ} {b : X → ℝ}

/-- Integration on a compact support preserves analyticity on a neighbourhood of the arc. -/
theorem total_diff (hi : p i = fun μ => (y μ : ℂ))
    (cl : Continuous l) (kl : HasCompactSupport l) (cb : Continuous b) (kb : HasCompactSupport b)
    (h : ∀ z ∈ arc, ∀ t ∈ tsupport l, ∀ ξ ∈ tsupport b, Good o T J i u (curve p s t z,ξ)) :
    ∀ z ∈ arc, AnalyticAt ℂ (total o T J i u p s l b) z := by
  let f : ℂ × ℝ × X → Q k := fun w => curve p s w.2.1 w.1
  have c : Continuous f := (along_cont.comp (continuous_const.prodMk continuous_fst)).prodMk
    (by fun_prop)
  have op := (good_open (o:=o) (T:=T) (J:=J) (i:=i) (u:=u)).preimage
    (c.prodMk continuous_snd.snd)
  have hk : IsCompact (tsupport l ×ˢ tsupport b) := IsCompact.prod kl kb
  obtain ⟨U,B,ho,_,hu,hb,hg⟩ := generalized_tube_lemma arc_compact hk op
    (fun w hw => h _ hw.1 _ hw.2.1 _ hw.2.2)
  let F := fun z (x : ℝ × X) => (l x.1 : ℂ) * (b x.2 : ℂ) * valAt o T J i u p s z x
  have d : DifferentiableOn ℂ (fun z => ∫ x in tsupport l ×ˢ tsupport b, F z x) U := by
    refine Wick.differentiableOn_setIntegral hk ho ?_ fun x hx z hz => ?_
    · intro w hw
      have cv := joined_cont (a:=w) c continuous_snd.snd (fun _ => along_flat hi _ _ _)
        (show Good o T J i u (f w,w.2.2) from hg ⟨hw.1,hb hw.2⟩)
      exact (((continuous_ofReal.comp (cl.comp continuous_snd.fst)).mul
        (continuous_ofReal.comp (cb.comp continuous_snd.snd))).continuousAt.mul cv).continuousWithinAt
    · obtain ⟨N,hN,hm,E,_,de,e⟩ : Good o T J i u (curve p s x.1 z,x.2) :=
        @hg (z,x) ⟨hz,hb hx⟩
      have dc := curve_diff p s x.1
      have d := (de _ hm).comp z (dc z)
      have eq : (fun z => valAt o T J i u p s z x) =ᶠ[𝓝 z]
          fun z => E (curve p s x.1 z,x.2) := by
        filter_upwards [(dc.continuous.prodMk (continuous_const (y:=x.2))).continuousAt
          (x:=z) (hN.mem_nhds hm)] with a ha
        exact e _ ha (along_flat hi _ _ _)
      exact ((d.congr_of_eventuallyEq eq).const_mul _).differentiableWithinAt
  have e : (fun z => ∫ x in tsupport l ×ˢ tsupport b, F z x) = total o T J i u p s l b := by
    funext z
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_cases a : x.1 ∈ tsupport l
    · simp [F,image_eq_zero_of_notMem_tsupport (show x.2 ∉ tsupport b from fun h => hx ⟨a,h⟩)]
    · simp [F,image_eq_zero_of_notMem_tsupport a]
  rw [e] at d
  exact fun _ hz => d.analyticOnNhd ho _ (hu hz)

/-- Fubini expresses the time component in terms of the spatial slices. -/
theorem total_slice (hi : p i = fun μ => (y μ : ℂ))
    (cl : Continuous l) (kl : HasCompactSupport l) (cb : Continuous b) (kb : HasCompactSupport b)
    (h : ∀ t ∈ tsupport l, ∀ ξ ∈ tsupport b, Good o T J i u (curve p s t I,ξ)) :
    total o T J i u p s l b I = ∫ t, (l t : ℂ) * slice o T J i u p s b t := by
  let F := fun x : ℝ × X => (l x.1 : ℂ) * (b x.2 : ℂ) * valAt o T J i u p s I x
  let K := tsupport l ×ˢ tsupport b
  have hk : IsCompact K := IsCompact.prod kl kb
  have hf : support F ⊆ K := by
    intro x hx
    constructor
    · by_contra hn
      exact hx (by simp [F,image_eq_zero_of_notMem_tsupport hn])
    · by_contra hn
      exact hx (by simp [F,image_eq_zero_of_notMem_tsupport hn])
  have c : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ K
    · have cv := joined_cont (a:=x) (f:=fun x : ℝ × X => curve p s x.1 I)
        (continuous_const.prodMk (by fun_prop)) continuous_snd (fun _ => along_flat hi _ _ _)
        (h _ hx.1 _ hx.2)
      exact (((continuous_ofReal.comp (cl.comp continuous_fst)).mul (continuous_ofReal.comp (cb.comp continuous_snd))).continuousAt.mul cv)
    · refine (continuousAt_const (y:=(0:ℂ))).congr ?_
      filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hx] with w hw
      exact (notMem_support.mp (mt (@hf w) hw)).symm
  have it : Integrable F (volume.prod volume) :=
    c.integrable_of_hasCompactSupport (.of_support_subset_isCompact hk hf)
  refine (integral_prod F it).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp only [slice, ← integral_const_mul, F, mul_assoc]

/-- Slices depend continuously on time away from the coincident imaginary time. -/
theorem slice_cont (hi : p i = fun μ => (y μ : ℂ)) (cb : Continuous b) (kb : HasCompactSupport b)
    {t : ℝ} (ht : t ≠ 0) (hr : Room i (curve p s t I)) (W : Wightman o T) :
    ContinuousAt (slice o T J i u p s b) t := by
  let U := {a : ℝ | a ≠ 0} ∩ {a : ℝ | Room i (curve p s a I)}
  have c : Continuous fun a : ℝ => curve p s a I := continuous_const.prodMk (by fun_prop)
  have hu : IsOpen U := isOpen_ne.inter ((room_open i).preimage c)
  letI : LocallyCompactSpace U := hu.locallyCompactSpace
  let F := fun (a : U) (ξ : X) => (b ξ : ℂ) * valAt o T J i u p s I (a,ξ)
  have cf : Continuous (uncurry F) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hg : gap i (curve p s x.1 I) ≠ 0 := by
      rw [curve_gap hi]; simpa using x.1.property.1
    exact ((continuous_ofReal.comp (cb.comp continuous_snd)).continuousAt.mul
      (joined_cont (a:=x) (c.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd
        (fun _ => along_flat hi _ _ _) (good_off W x.1.property.2 (along_flat hi _ _ _) hg x.2)))
  have d : Continuous (fun a : U => slice o T J i u p s b a) := by
    have e : (fun a : U => slice o T J i u p s b a) = fun a : U => ∫ ξ in tsupport b, F a ξ := by
      funext a
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun ξ h => by
        simp [image_eq_zero_of_notMem_tsupport h])).symm
    rw [e]
    exact continuous_parametric_integral_of_continuous cf kb
  exact (continuousOn_iff_continuous_restrict.mpr d).continuousAt (hu.mem_nhds ⟨ht,hr⟩)

/-- Holomorphic equality on real parameters near zero propagates along the arc. -/
theorem along_unique {f : ℂ → ℂ} (h : ∀ z ∈ arc, AnalyticAt ℂ f z)
    (e : ∀ᶠ t : ℝ in 𝓝 0, f t = 0) : f I = 0 := by
  let U := {z | AnalyticAt ℂ f z}
  have op : IsOpen U := isOpen_analyticAt ℂ f
  have hc : IsPreconnected arc :=
    isPreconnected_Icc.image _ (by fun_prop)
  have sub := hc.subset_connectedComponentIn arc_zero (show arc ⊆ U from h)
  have an : AnalyticOnNhd ℂ f (connectedComponentIn U 0) := fun _ hz =>
    connectedComponentIn_subset U 0 hz
  have tn : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  exact an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_connectedComponentIn
    (sub arc_zero) (tn.frequently (e.filter_mono nhdsWithin_le_nhds).frequently) (sub arc_I)


end TargetReconstruction.Flux.Jump
end
