import TargetReconstruction.MomentumFromLower.Nodes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Flux around a word by removing one field at a time -/

namespace TargetReconstruction.Lower
open Filter Paper TargetReconstruction TargetReconstruction.Words LineDeriv
open scoped Topology ContDiff SchwartzMap Manifold
noncomputable section

variable {V : Type} {u t w z : Word V} {χ ψ : Test}

/-- A smooth test equal to one near a compact set. -/
private theorem cutoff {K O : Set Space} (hk : IsCompact K) (ho : IsOpen O) (h : K ⊆ O) :
    ∃ χ : Test, HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨B, hb, hkb, hbo⟩ := exists_compact_between hk ho h
  obtain ⟨A, ha, hka, hab⟩ := exists_compact_between hk isOpen_interior hkb
  obtain ⟨g, hg, _, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := ⊤) 𝓘(ℝ, Space) isOpen_interior ha.isClosed hab
  have hgb : tsupport g ⊆ B :=
    closure_minimal (hs ▸ interior_subset : Function.support g ⊆ B) hb.isClosed
  have hc : HasCompactSupport g := hb.of_isClosed_subset (isClosed_tsupport _) hgb
  have hℂ := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let χ : Test := hℂ.toSchwartzMap (Complex.ofRealCLM.contDiff.comp
    (contMDiff_iff_contDiff.mp hg))
  refine ⟨χ, hℂ, (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero g).trans
    (hgb.trans hbo), ?_⟩
  intro x hx
  filter_upwards [isOpen_interior.mem_nhds (hka hx)] with y hy
  change (g y : ℂ) = 1
  rw [(h1 y).mp (interior_subset hy), Complex.ofReal_one]

/-- Isolate the field between two outside words. -/
private theorem isolate (e : V × Test) (hd : Disjoined (u ++ e :: t)) :
    ∃ ψ : Test, Around ψ [e] (u ++ t) := by
  let F := ⋃ a ∈ {a | a ∈ u ++ t}, tsupport a.2
  have hf : IsClosed F := (u ++ t).finite_toSet.isClosed_biUnion
    (fun a _ => isClosed_tsupport a.2)
  have he := hd.1 e (List.mem_append.mpr (.inr List.mem_cons_self))
  have hsub : tsupport e.2 ⊆ Fᶜ := by
    intro x hx hF
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hF
    have hp := List.pairwise_append.mp hd.2
    rcases List.mem_append.mp ha with ha | ha
    · exact Set.disjoint_left.mp (hp.2.2 a ha e List.mem_cons_self) hxa hx
    · exact Set.disjoint_left.mp ((List.pairwise_cons.mp hp.2.1).1 a ha) hx hxa
  obtain ⟨ψ, hc, hs, h1⟩ := cutoff he.isCompact hf.isOpen_compl hsub
  refine ⟨ψ, hc, by simpa using h1, ?_⟩
  intro a ha
  exact Set.disjoint_left.mpr fun _ hx hxa => hs hx (Set.mem_iUnion₂.mpr ⟨a, ha, hxa⟩)

private theorem off_zero {f : Test} (h : Disjoint (tsupport χ) (tsupport f))
    {x : Space} (hx : x ∈ tsupport f) : ∀ᶠ y in 𝓝 x, χ y = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (Set.disjoint_right.mp h hx)

/-- The derivative of the cutoff misses every field, inside and outside. -/
private theorem shell (h : Around χ w u) (hd : Disjoined z)
    (cover : ∀ e ∈ z, e ∈ w ∨ e ∈ u) (v : V) (μ : Fin 4) :
    Disjoined ((v, der μ χ) :: z) := by
  have hs : tsupport (der μ χ) ⊆ tsupport χ := SchwartzMap.tsupport_lineDerivOp_subset _ _
  refine ⟨List.forall_mem_cons.mpr ⟨h.compact.isCompact.of_isClosed_subset
    (isClosed_tsupport _) hs, hd.1⟩, List.pairwise_cons.mpr ⟨?_, hd.2⟩⟩
  intro e he
  rcases cover e he with hw | hu
  · refine Set.disjoint_right.mpr fun x hx => notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [(h.one e hw x hx).eventually_nhds] with y hy
    have hlocal : ⇑χ =ᶠ[𝓝 y] Function.const Space (1 : ℂ) := hy
    change der μ χ y = 0
    rw [der, SchwartzMap.lineDerivOp_apply_eq_fderiv, hlocal.fderiv_eq, fderiv_const]
    rfl
  · exact (h.off e hu).mono_left hs

/-- Adding a test away from all fields preserves a one-field cutoff. -/
private theorem add_off {e : V × Test} (hp : Around ψ [e] t)
    (hc : Around χ [] (e :: t)) : Around (ψ + χ) [e] t := by
  refine ⟨hp.compact.add hc.compact, ?_, ?_⟩
  · intro b hb x hx
    obtain rfl := List.mem_singleton.mp hb
    filter_upwards [hp.one b (by simp) x hx, off_zero (hc.off b List.mem_cons_self) hx]
      with y hy hy'
    simp only [add_apply, hy, hy', add_zero]
  · intro b hb
    refine Set.disjoint_right.mpr fun x hx => notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [off_zero (hp.off b hb) hx, off_zero (hc.off b (List.mem_cons_of_mem _ hb)) hx]
      with y hy hy'
    change (ψ + χ) y = 0
    simp only [add_apply, hy, hy', add_zero]

/-- Subtracting the cutoff at the first field leaves a cutoff at the tail. -/
private theorem remove_first {e : V × Test} (hc : Around χ (e :: w) (u ++ t))
    (hp : Around ψ [e] (u ++ (w ++ t))) : Around (χ - ψ) w ((u ++ [e]) ++ t) := by
  refine ⟨hc.compact.sub hp.compact, ?_, ?_⟩
  · intro b hb x hx
    have hb' : b ∈ u ++ (w ++ t) := List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hb)))
    filter_upwards [hc.one b (List.mem_cons_of_mem _ hb) x hx, off_zero (hp.off b hb') hx]
      with y hy hy'
    simp only [sub_apply, hy, hy', sub_zero]
  · intro b hb
    refine Set.disjoint_right.mpr fun x hx => notMem_tsupport_iff_eventuallyEq.mpr ?_
    have hcase : b = e ∨ b ∈ u ++ t := by
      simp only [List.mem_append, List.mem_singleton] at hb ⊢
      tauto
    rcases hcase with rfl | hb'
    · filter_upwards [hc.one b List.mem_cons_self x hx, hp.one b (by simp) x hx]
        with y hy hy'
      change (χ - ψ) y = 0
      simp only [sub_apply, hy, hy', sub_self]
    · have hb'' : b ∈ u ++ (w ++ t) := by
        simp only [List.mem_append] at hb' ⊢
        tauto
      filter_upwards [off_zero (hc.off b hb') hx, off_zero (hp.off b hb'') hx]
        with y hy hy'
      change (χ - ψ) y = 0
      simp only [sub_apply, hy, hy', sub_self]

variable [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ} {M : Submodule ℂ V}
  {Θ : Fin 4 → Fin 4 → V}

private theorem flux_linear (law : SmearedLaws W) (Θ : Fin 4 → Fin 4 → V) (σ : Fin 4)
    (a : ℂ) (hc : ∀ v μ, Disjoined ((v, der μ χ) :: z))
    (hp : ∀ v μ, Disjoined ((v, der μ ψ) :: z)) :
    flux W Θ σ (a • χ + ψ) z = a * flux W Θ σ χ z + flux W Θ σ ψ z := by
  unfold flux
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [der, lineDerivOp_add, lineDerivOp_smul]
  exact law.linear_test [] z a (Θ μ σ) (der μ χ) (der μ ψ) (hc _ μ) (hp _ μ)

private theorem flux_add (law : SmearedLaws W) (Θ : Fin 4 → Fin 4 → V) (σ : Fin 4)
    (hc : ∀ v μ, Disjoined ((v, der μ χ) :: z))
    (hp : ∀ v μ, Disjoined ((v, der μ ψ) :: z)) :
    flux W Θ σ (χ + ψ) z = flux W Θ σ χ z + flux W Θ σ ψ z := by
  simpa only [one_smul, one_mul] using flux_linear law Θ σ 1 hc hp

/-- With no enclosed field the flux is zero. -/
private theorem flux_zero (law : SmearedLaws W) (move : MoveLaw W) (onField : FluxOn W M Θ)
    (σ : Fin 4) (hl : LabelsIn M z) (hd : Disjoined z) (hc : Around χ [] z) :
    flux W Θ σ χ z = 0 := by
  cases z with
  | nil =>
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h := move μ [(Θ μ σ, χ)] (by simpa [Disjoined] using hc.compact)
    simpa [moves] using h
  | cons e t =>
    obtain ⟨v, f⟩ := e
    obtain ⟨ψ, hp⟩ := isolate (u := []) (t := t) (v, f) hd
    have hadd := flux_add law Θ σ
      (shell hp hd (by simp)) (shell hc hd (by simp))
    have hsame := (onField [] t v f (ψ + χ) σ hl hd (add_off hp hc)).trans
      (onField [] t v f ψ σ hl hd hp).symm
    exact add_left_cancel (hadd.symm.trans (hsame.trans (add_zero _).symm))

theorem fluxNode : FluxNode := by
  intro V _ _ W M Θ law move onField u w t
  induction w generalizing u with
  | nil =>
    intro χ σ hl hd hc
    simp only [List.append_nil, moves, List.map_nil, List.sum_nil] at hl hd ⊢
    exact flux_zero law move onField σ hl hd hc
  | cons e w ih =>
    obtain ⟨v, f⟩ := e
    intro χ σ hl hd hc
    simp only [List.append_assoc, List.cons_append] at hl hd ⊢
    obtain ⟨ψ, hp⟩ := isolate (u := u) (t := w ++ t) (v, f) hd
    have hr := remove_first hc hp
    have hadd := flux_add law Θ σ (shell hp hd (by
      intro b hb
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto)) (shell hr hd (by
      intro b hb
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto))
    rw [add_sub_cancel] at hadd
    have htail := ih (u ++ [(v, f)]) (χ - ψ) σ
      (by simpa only [List.append_assoc, List.nil_append, List.cons_append] using hl)
      (by simpa only [List.append_assoc, List.nil_append, List.cons_append] using hd) hr
    simp only [List.append_assoc, List.nil_append, List.cons_append] at htail
    rw [hadd, onField u (w ++ t) v f ψ σ hl hd hp, htail]
    simp only [moves, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      List.cons_append]

end
end TargetReconstruction.Lower
