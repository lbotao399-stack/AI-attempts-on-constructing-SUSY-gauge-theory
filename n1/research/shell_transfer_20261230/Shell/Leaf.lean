import Shell.Ward

/-! # The leaf `LocalWard` -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum cube Apart)
open LatticeDag.Xi (Small Radial Pair periods WardP)

namespace Shell

variable {T : Theory} {ω ν : Word T.L → ℂ} {ch : Module.End ℂ T.L} {d : ℝ} {r : ℕ → ℝ}

/-- The functional of the field next to the current. -/
theorem second_loc (R : Rules T (SepP d) ν) {J : T.L} (oJ : T.par J = -J) {V : T.L} (hp : T.par V = V ∨ T.par V = -V) {f₀ : Test}
    {l : Word T.L} {K : Set E4} (hK : IsCompact K) (hQ : K ⊆ cube d) (h0 : Sep (cube d) (periods d) (f₀ :: tests l))
    (o0 : Off (periods d) K (tsupport f₀)) (ol : ∀ f ∈ tests l, Off (periods d) K (tsupport f)) : Loc K fun f => ν ((J, f₀) :: (V, f) :: l) := by
  have hoff : ∀ f ∈ tests ((J, f₀) :: l), Off (periods d) K (tsupport f) := fun f hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact o0
    · exact ol f hf
  have L := first_loc (sepP_eq d ▸ R) (l := (J, f₀) :: l) h0 hK hQ hoff V
  have dom (f : Test) (hf : tsupport f ⊆ K) : SepP d (tests ([] ++ (V, f) :: (J, f₀) :: l)) :=
    sepP_iff.2 (sep_cons.2 ⟨⟨hK.of_isClosed_subset (isClosed_tsupport _) hf, hf.trans hQ, fun g hg => (hoff g hg).mono hf subset_rfl⟩, h0⟩)
  rcases hp with hp | hp
  · exact Loc.congr L hK.isClosed fun f hf => (R.even [] l V J f f₀ (dom f hf) hp).symm
  · have L2 := Loc.comb (⟨fun _ _ _ _ _ => by simp, 0, 0, le_rfl, fun _ _ => by simp⟩ : Loc K fun _ => 0) L (-1)
    exact Loc.congr L2 hK.isClosed fun f hf => by
      have := R.odd [] l V J f f₀ (dom f hf) hp oJ
      simp only [List.nil_append] at this
      rw [this]; ring

/-- The Ward identity for a field of definite parity. -/
theorem ward_pure (p : Pair T ω ν ch d r) {V : T.L} (hp : T.par V = V ∨ T.par V = -V) {m : ℕ} (hV : V ∈ T.dim m) {g F : Test} {l : Word T.L}
    (hs : SepP d (tests ((V, g) :: l))) (cF : HasCompactSupport F) (sF : tsupport F ⊆ cube d)
    (h1 : ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1)
    (per : ∀ x ∈ tsupport F, ∀ y ∈ tsupport g, ∀ k : Fin 4 → ℤ, (∀ μ, x μ = y μ + d * k μ) → k = 0)
    (hfar : ∀ f ∈ tests l, ∀ x ∈ tsupport F, ∀ y ∈ tsupport f, Apart d x y) :
    ∑ μ, ν ((T.Jb μ 0, partialT μ F) :: (V, g) :: l) = ν ((T.δb 0 V, g) :: l) := by
  have hd := p.d_pos
  have R : Rules T (Sep (cube d) (periods d)) ν := sepP_eq d ▸ p.rules
  have fl := p.vac.fluxb 0
  obtain ⟨O, hO, gO, F1⟩ := h1
  have hs' : Sep (cube d) (periods d) (g :: tests l) := sepP_iff.1 hs
  obtain ⟨⟨cg, gQ, go⟩, hl⟩ := sep_cons.1 hs'
  have farF : ∀ u ∈ tests l, Off (periods d) (tsupport F) (tsupport u) := fun u hu x hx y hy =>
    (LatticeDag.Xi.apart_iff d x y).1 (hfar u hu x hx y hy)
  -- the profiles
  obtain ⟨ψ, cψ, sψ, rad, one⟩ := LatticeDag.Xi.exists_ball (ε := 1) one_pos
  have sψ' : tsupport ψ ⊆ closedBall 0 1 := fun x hx => by
    have : ‖x‖ ^ 2 ≤ 1 := sψ hx
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg x]
  obtain ⟨F₀, cF₀, -, F₀1, -⟩ := GoT.Band.exists_cutoff (K := closedBall (0 : E4) 1) (isCompact_closedBall 0 1) isOpen_univ (Set.subset_univ _)
  obtain ⟨O₀, hO₀, bO, O1⟩ := mem_nhdsSet_iff_exists.1 F₀1
  choose k qk using fun (j : ℕ) (z : E4) => LatticeDag.Xi.exists_scaled (p.r_pos j) z F₀
  choose e qe using fun (j : ℕ) (z : E4) => LatticeDag.Xi.exists_scaled (p.r_pos j) z ψ
  choose h qh using fun (μ : Fin 4) (j : ℕ) (z : E4) => LatticeDag.Xi.exists_scaled (p.r_pos j) z (partialT μ F₀)
  have S : Probe T r F₀ ψ O₀ k e h := ⟨p.r_pos, p.r_lim, cF₀, cψ, one, hO₀, sψ'.trans bO, O1, qk, qe, qh⟩
  -- the expansions
  have ev : Even (7 + m + (m + 1)) := ⟨m + 4, by ring⟩
  choose D hD ex using fun μ => p.common 7 m (m + 1) ev (T.Jb μ 0) (p.clauses.multiplet.J_dim μ 0).2 V hV (Or.inr (fl.odd μ)) hp
    (partialT μ F₀) ψ ψ (sepA_two.2 ⟨S.compact μ, cψ, S.apart μ⟩) cψ rad one
  have ha : (0 : ℝ) < 3 + ((((m + 1 : ℕ) : ℝ) + 2 - ((7 : ℕ) : ℝ) - (m : ℝ)) / 2 - 1 / 10) := by push_cast; ring_nf; norm_num
  have δV : T.δb 0 V ∈ T.dim (m + 1) := (p.clauses.charges.δ_dim 0 m V hV).2
  obtain ⟨N0, lim⟩ := S.total_limit p.vac fl ha (p.clauses.spaces.dim_finite _) hD δV fun μ l K hK hl hd =>
    (ex μ (h μ) e e (qh μ) qe qe l K hK).1 hl hd
  have fade := S.flux_fade (zoneP hd) R hl cg.isCompact gQ go ha N0 fun μ =>
    (ex μ (h μ) e e (qh μ) qe qe l _ cg.isCompact).2 (sepP_iff.2 hl) gQ fun f hf x hx y hy => (LatticeDag.Xi.apart_iff d x y).2 (go f hf x hx y hy)
  -- the room around the field
  obtain ⟨s, s0, s3, kK, kQ, kO, kF, kl, kd⟩ := exists_room hd hs cF hO gO F1 per
  have near := near_cthickening (s := s) (tsupport g)
  have dF (μ : Fin 4) : Sep (cube d) (periods d) (partialT μ F :: tests l) := by
    have sp := LatticeDag.Xi.partial_support μ F
    exact sep_cons.2 ⟨⟨LatticeDag.Xi.partial_compact cF, sp.trans sF, fun u hu => (farF u hu).mono sp subset_rfl⟩, hl⟩
  let M : Test → ℂ := fun f => ∑ μ, ν ((T.Jb μ 0, partialT μ F) :: (V, f) :: l)
  have LM : Loc (cthickening s (tsupport g)) M :=
    Loc.fsum _ fun μ => second_loc p.rules (fl.odd μ) hp kK kQ (dF μ) (kd μ) kl
  have L1 (W : T.L) : Loc (cthickening s (tsupport g)) fun f => ν ((W, f) :: l) := first_loc R hl kK kQ kl W
  have fade2 : Fade (fun j z => M (e j z) + (-1) * ν ((total r D j, e j z) :: l)) (tsupport g) := by
    refine fade.congr ?_
    filter_upwards [scaled_shrink p.r_pos p.r_lim cψ qe s0, scaled_shrink p.r_pos p.r_lim cF₀ qk s0,
      eventually_beside (zoneP hd) p.r_pos p.r_lim hl cg.isCompact gQ go cψ qe,
      eventually_beside (zoneP hd) p.r_pos p.r_lim hl cg.isCompact gQ go cF₀ qk] with j a1 a2 a3 a4 z hz
    have sub : tsupport (e j z) ⊆ cthickening s (tsupport g) := (a1 z).trans (near z hz)
    have sH : tsupport (cut r k j z) ⊆ tsupport (k j z) := tsupport_smul _ _
    rw [replace_cut hd p.rules fl.conserved s3 cF sF hO F1 farF (sub.trans kO) (kF.mono sub subset_rfl)
      (fun μ => (kd μ).mono sub subset_rfl) (S.cut_one j z) (a1 z) (sH.trans (a2 z)) (a3 z hz)
      (sep_shrink (List.Forall₂.cons sH (List.forall₂_same.2 fun _ _ => subset_rfl)) (a4 z hz))]
    simp only [M]; ring
  -- the limit
  have ce (j) : HasCompactSupport (e j 0) := scaled_compact (p.r_pos j) (qe j 0) cψ
  have t1 := smeared_fade p.r_pos p.r_lim cψ qe ce (fun j => Loc.comb LM (L1 (total r D j)) (-1)) kK.isClosed cg s0 near fade2
  have t2 := smeared_limit p.r_pos p.r_lim cψ one qe ce LM kK.isClosed cg s0 near
  haveI := p.clauses.spaces.dim_finite (m + 1)
  have t3 := pair_limit (E := T.dim (m + 1)) (F := fun j W => ν (((W : T.L), conv g (e j 0) cg (ce j)) :: l)) (G := fun W => ν (((W : T.L), g) :: l))
    (V := fun j => ⟨total r D j, (T.dim _).sum_mem fun μ _ => (T.dim _).smul_mem _ (hD μ j)⟩) (W := ⟨T.δb 0 V, δV⟩) (by
      filter_upwards [scaled_shrink p.r_pos p.r_lim cψ qe s0] with j hj
      have sub := conv_support cg (ce j) kK.isClosed near (hj 0)
      have L := first_linear R (l := l) (f := conv g (e j 0) cg (ce j)) (sep_cons.2 ⟨⟨kK.of_isClosed_subset (isClosed_tsupport _) sub,
        sub.trans kQ, fun f hf => (kl f hf).mono sub subset_rfl⟩, hl⟩)
      exact ⟨fun x y => L.map_add x y, fun c x => L.map_smul c x⟩)
    (by
      have L := first_linear R (l := l) (f := g) hs'
      exact ⟨fun x y => L.map_add x y, fun c x => L.map_smul c x⟩)
    (fun W => smeared_limit p.r_pos p.r_lim cψ one qe ce (L1 W) kK.isClosed cg s0 near)
    (fun ℓ => by
      obtain ⟨ℓ', hℓ⟩ := ℓ.exists_extend
      have q := (lim ℓ').add_const (ℓ' (T.δb 0 V))
      simp only [map_sub, sub_add_cancel, zero_add] at q
      have e1 (W : T.dim (m + 1)) : ℓ W = ℓ' W := by rw [← hℓ]; rfl
      simpa only [e1] using q)
  have t4 := t2.sub t3
  have t5 : M g - ν ((T.δb 0 V, g) :: l) = 0 := tendsto_nhds_unique t4 (t1.congr fun j => by ring)
  exact sub_eq_zero.1 t5

/-- **The leaf `LocalWard`.** -/
theorem localWard : LatticeDag.Xi.LocalWard := by
  intro T ω ν ch d r p V g F l hs cF sF h1 per hfar
  obtain ⟨m, hV⟩ := p.clauses.spaces.dim_top V
  have hP : T.par V ∈ T.dim m := p.clauses.rotations.rot_dim _ _ _ hV
  have pp : T.par (T.par V) = V := TorusSum.par_par V
  let A : T.L := (2 : ℂ)⁻¹ • (V + T.par V)
  let B : T.L := (2 : ℂ)⁻¹ • (V - T.par V)
  have hA : T.par A = A := by simp only [A]; rw [map_smul, map_add, pp, add_comm]
  have hB : T.par B = -B := by simp only [B]; rw [map_smul, map_sub, pp, ← smul_neg, neg_sub]
  have eV : V = A + B := by simp only [A, B]; module
  have wA := ward_pure p (Or.inl hA) ((T.dim m).smul_mem _ ((T.dim m).add_mem hV hP)) (g := g) hs cF sF h1 per hfar
  have wB := ward_pure p (Or.inr hB) ((T.dim m).smul_mem _ ((T.dim m).sub_mem hV hP)) (g := g) hs cF sF h1 per hfar
  have R : Rules T (Sep (cube d) (periods d)) ν := sepP_eq d ▸ p.rules
  have hs' : Sep (cube d) (periods d) (g :: tests l) := sepP_iff.1 hs
  obtain ⟨O, hO, gO, F1⟩ := h1
  obtain ⟨s, s0, -, -, -, -, -, -, kd⟩ := exists_room p.d_pos hs cF hO gO F1 per
  have dom (μ : Fin 4) : Sep (cube d) (periods d) (partialT μ F :: g :: tests l) := by
    have sp := LatticeDag.Xi.partial_support μ F
    refine sep_cons.2 ⟨⟨LatticeDag.Xi.partial_compact cF, sp.trans sF, fun u hu => ?_⟩, hs'⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact (zoneP p.d_pos).off_symm ((kd μ).mono (self_subset_cthickening _) subset_rfl)
    · exact fun x hx y hy => (LatticeDag.Xi.apart_iff d x y).1 (hfar u hu x (sp hx) y hy)
  have e1 (μ : Fin 4) : ν ((T.Jb μ 0, partialT μ F) :: (V, g) :: l) =
      ν ((T.Jb μ 0, partialT μ F) :: (A, g) :: l) + ν ((T.Jb μ 0, partialT μ F) :: (B, g) :: l) := by
    have := R.label [(T.Jb μ 0, partialT μ F)] l A B 1 g (dom μ)
    rw [one_smul, one_mul, ← eV] at this
    exact this
  rw [Finset.sum_congr rfl fun μ _ => e1 μ, Finset.sum_add_distrib, wA, wB, ← (first_linear R hs').map_add, ← map_add, ← eV]

end Shell
