import Shell.Probe
import TorusSum.Flux

/-! # The local Ward identity passes to the torus: `LocalWard`

The flux of `J̄` through a small sphere around `V` at `z` is one coefficient `X_j`, the same in the vacuum and on the torus (`Probe.flux_fade`). In
the vacuum `X_j → δ̄V` (`Probe.total_limit`). On the torus the small sphere may be replaced by the given cutoff `F`, because `F` minus the small
cutoff vanishes near the field and the current is conserved. Smearing over the center gives the identity. -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum cube Apart)
open LatticeDag.Xi (Small Radial Pair periods WardP)

namespace Shell

section
variable {K : Set E4} {ℓ ℓ' : Test → ℂ}

theorem Loc.congr (h : Loc K ℓ) (hK : IsClosed K) (e : ∀ f : Test, tsupport f ⊆ K → ℓ' f = ℓ f) : Loc K ℓ' := by
  refine ⟨fun c f f' hf hf' => ?_, ?_⟩
  · rw [e (c • f + f') ((suppIn K hK).add_mem ((suppIn K hK).smul_mem c (x := f) hf) (y := f') hf'), e _ hf, e _ hf', h.lin c f f' hf hf']
  · obtain ⟨C, m, hC, hb⟩ := h.bdd
    exact ⟨C, m, hC, fun f hf => by rw [e f hf]; exact hb f hf⟩

theorem Loc.comb (h : Loc K ℓ) (h' : Loc K ℓ') (c : ℂ) : Loc K fun f => ℓ f + c * ℓ' f := by
  refine ⟨fun a f f' hf hf' => ?_, ?_⟩
  · rw [h.lin a f f' hf hf', h'.lin a f f' hf hf']; ring
  · obtain ⟨C, m, hC, hb⟩ := h.bdd
    obtain ⟨C', m', hC', hb'⟩ := h'.bdd
    refine ⟨C + ‖c‖ * C', max m m', by positivity, fun f hf => ?_⟩
    calc ‖ℓ f + c * ℓ' f‖ ≤ ‖ℓ f‖ + ‖c‖ * ‖ℓ' f‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ C * sn (max m m') f + ‖c‖ * (C' * sn (max m m') f) :=
        add_le_add ((hb f hf).trans (mul_le_mul_of_nonneg_left (sn_mono (le_max_left _ _) f) hC))
          (mul_le_mul_of_nonneg_left ((hb' f hf).trans (mul_le_mul_of_nonneg_left (sn_mono (le_max_right _ _) f) hC')) (norm_nonneg _))
      _ = _ := by ring

theorem Loc.fsum {ι : Type*} (s : Finset ι) {ℓ : ι → Test → ℂ} (h : ∀ i, Loc K (ℓ i)) : Loc K fun f => ∑ i ∈ s, ℓ i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (⟨fun _ _ _ _ _ => by simp, 0, 0, le_rfl, fun _ _ => by simp⟩ : Loc K fun _ => 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simpa using Loc.comb (h i) ih 1

end

variable {T : Theory} {ω ν : Word T.L → ℂ} {ch : Module.End ℂ T.L} {d : ℝ} {r : ℕ → ℝ}

/-- Periods different from zero. -/
def far (d : ℝ) : Set E4 := periods d ∩ {w | d ≤ ‖w‖}

theorem zoneFar (hd : 0 < d) : Zone Set.univ (far d) :=
  ⟨isOpen_univ, (LatticeDag.Xi.periods_closed hd).inter (isClosed_le continuous_const continuous_norm),
    fun x hx => ⟨(zoneP hd).neg x hx.1, by simpa using hx.2⟩, d, hd, fun x hx h => absurd hx.2 (not_le.2 h)⟩

/-- The data near the field `V` smeared with `g`. -/
theorem exists_room (hd : 0 < d) {g F : Test} {l : List Test} (hs : SepP d (g :: l)) (cF : HasCompactSupport F) {O : Set E4} (hO : IsOpen O)
    (gO : tsupport g ⊆ O) (F1 : ∀ x ∈ O, F x = 1)
    (per : ∀ x ∈ tsupport F, ∀ y ∈ tsupport g, ∀ k : Fin 4 → ℤ, (∀ μ, x μ = y μ + d * k μ) → k = 0) : ∃ s > 0, s ≤ d / 3 ∧
      IsCompact (cthickening s (tsupport g)) ∧ cthickening s (tsupport g) ⊆ cube d ∧ cthickening s (tsupport g) ⊆ O ∧
      Off (far d) (cthickening s (tsupport g)) (tsupport F) ∧ (∀ f ∈ l, Off (periods d) (cthickening s (tsupport g)) (tsupport f)) ∧
      ∀ μ, Off (periods d) (cthickening s (tsupport g)) (tsupport (partialT μ F)) := by
  obtain ⟨⟨cg, gQ, go⟩, hl⟩ := sep_cons.1 (sepP_iff.1 hs)
  let L : List Test := (List.ofFn fun μ : Fin 4 => partialT μ F) ++ l
  have offF : Off (far d) (tsupport g) (tsupport F) := (zoneFar hd).off_symm fun x hx y hy q => by
    obtain ⟨⟨k, hk⟩, q2⟩ := q
    have k0 := per x hx y hy k fun μ => by
      have := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) hk) μ
      simp at this
      linarith
    rw [Set.mem_setOf_eq, ← hk, k0] at q2
    have : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => d * (((0 : Fin 4 → ℤ) μ : ℤ) : ℝ)‖ = 0 := by
      rw [norm_eq_zero]; ext μ; simp
    linarith
  have offd (μ : Fin 4) : Off (periods d) (tsupport g) (tsupport (partialT μ F)) := fun x hx y hy q => by
    by_cases n : x - y = 0
    · exact Set.disjoint_left.1 (LatticeDag.Xi.partial_away hO F1) hy (gO (sub_eq_zero.1 n ▸ hx))
    · exact offF x hx y (LatticeDag.Xi.partial_support μ F hy) ⟨q, period_norm hd q n⟩
  obtain ⟨s₁, p₁, k₁, q₁, o₁⟩ := (zoneP hd).room (l := L) (fun f hf => by
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨μ, rfl⟩ := List.mem_ofFn.1 hf
        exact LatticeDag.Xi.partial_compact cF
      · exact (hl.1 f hf).1) cg.isCompact gQ fun f hf => by
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨μ, rfl⟩ := List.mem_ofFn.1 hf
        exact offd μ
      · exact go f hf
  obtain ⟨s₂, p₂, h₂⟩ := cg.isCompact.exists_cthickening_subset_open (hO.inter ((zoneFar hd).open_off cF.isCompact))
    fun x hx => ⟨gO hx, fun y hy => offF x hx y hy⟩
  have i1 : cthickening (min (min s₁ s₂) (d / 3)) (tsupport g) ⊆ cthickening s₁ (tsupport g) :=
    cthickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _
  have i2 : cthickening (min (min s₁ s₂) (d / 3)) (tsupport g) ⊆ cthickening s₂ (tsupport g) :=
    cthickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _
  refine ⟨min (min s₁ s₂) (d / 3), lt_min (lt_min p₁ p₂) (by positivity), min_le_right _ _, cg.isCompact.cthickening, i1.trans q₁,
    fun x hx => (h₂ (i2 hx)).1, fun x hx => (h₂ (i2 hx)).2, fun f hf => (o₁ f (List.mem_append_right _ hf)).mono i1 subset_rfl, fun μ =>
      (o₁ _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨μ, rfl⟩))).mono i1 subset_rfl⟩

/-- The small cutoff may be replaced by the given one. -/
theorem replace_cut (hd : 0 < d) (R : Rules T (SepP d) ν) {J : Fin 4 → T.L} (cJ : ∑ μ, T.der μ (J μ) = 0) {V : T.L} {l : Word T.L} {F H f : Test}
    {z : E4} {s : ℝ} (hs : s ≤ d / 3) (cF : HasCompactSupport F) (sF : tsupport F ⊆ cube d) {O : Set E4} (hO : IsOpen O) (F1 : ∀ x ∈ O, F x = 1)
    (farF : ∀ u ∈ tests l, Off (periods d) (tsupport F) (tsupport u)) (fO : tsupport f ⊆ O) (fF : Off (far d) (tsupport f) (tsupport F))
    (fd : ∀ μ, Off (periods d) (tsupport f) (tsupport (partialT μ F))) (H1 : ∃ O, IsOpen O ∧ tsupport f ⊆ O ∧ ∀ x ∈ O, H x = 1)
    (sf : tsupport f ⊆ closedBall z s) (sH : tsupport H ⊆ closedBall z s) (hf : Sep (cube d) (periods d) (f :: tests l))
    (hH : Sep (cube d) (periods d) (H :: tests l)) :
    ∑ μ, ν ((J μ, partialT μ H) :: (V, f) :: l) = ∑ μ, ν ((J μ, partialT μ F) :: (V, f) :: l) := by
  have zn := zoneP hd
  obtain ⟨O', hO', fO', H1⟩ := H1
  obtain ⟨⟨cH, qH, oH⟩, hl⟩ := sep_cons.1 hH
  have sub : tsupport (F - H) ⊆ tsupport F ∪ tsupport H :=
    (suppIn _ ((isClosed_tsupport F).union (isClosed_tsupport H))).sub_mem (x := F) (y := H) Set.subset_union_left Set.subset_union_right
  have hG : Sep (cube d) (periods d) ((F - H) :: f :: tests l) := by
    refine sep_cons.2 ⟨⟨(cF.isCompact.union cH.isCompact).of_isClosed_subset (isClosed_tsupport _) sub, sub.trans (Set.union_subset sF qH),
      fun u hu => ?_⟩, hf⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · intro x hx y hy q
      by_cases n : x - y = 0
      · have e := sub_eq_zero.1 n
        refine not_mem_tsupport_iff_eventuallyEq.2 ?_ hx
        filter_upwards [hO.mem_nhds (fO (e ▸ hy)), hO'.mem_nhds (fO' (e ▸ hy))] with w w1 w2
        change F w - H w = 0
        rw [F1 w w1, H1 w w2, sub_self]
      · have pn := period_norm hd q n
        rcases sub hx with hx | hx
        · exact (zoneFar hd).off_symm fF x hx y hy ⟨q, pn⟩
        · have n1 := sH hx
          have n2 := sf hy
          rw [mem_closedBall, dist_eq_norm] at n1 n2
          have : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
            calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
              _ ≤ _ := norm_sub_le _ _
          linarith
    · exact fun x hx y hy => (sub hx).elim (fun h => farF u hu x h y hy) fun h => oH u hu x h y hy
  have zero := TorusSum.flux_zero R cJ (l := (V, f) :: l) (H := F - H) (sepP_iff.2 hG)
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← Finset.sum_sub_distrib, ← zero]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have dF : Sep (cube d) (periods d) (partialT μ F :: f :: tests l) := by
    have sp := LatticeDag.Xi.partial_support μ F
    refine sep_cons.2 ⟨⟨LatticeDag.Xi.partial_compact cF, sp.trans sF, fun u hu => ?_⟩, hf⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact zn.off_symm (fd μ)
    · exact (farF u hu).mono sp subset_rfl
  have dG : Sep (cube d) (periods d) (partialT μ (F - H) :: f :: tests l) :=
    sep_shrink (List.Forall₂.cons (LatticeDag.Xi.partial_support μ _) (List.forall₂_same.2 fun _ _ => subset_rfl)) hG
  have t := R.test [] ((V, f) :: l) (J μ) (-1) (partialT μ (F - H)) (partialT μ F) (sepP_iff.2 dG) (sepP_iff.2 dF)
  have e : (-1 : ℂ) • partialT μ (F - H) + partialT μ F = partialT μ H := by
    have : partialT μ (F - H) = partialT μ F - partialT μ H := map_sub (SchwartzMap.pderivCLM ℂ _) F H
    rw [this, neg_one_smul]; abel
  rw [List.nil_append, e] at t
  rw [t, List.nil_append, List.nil_append]; ring

end Shell
