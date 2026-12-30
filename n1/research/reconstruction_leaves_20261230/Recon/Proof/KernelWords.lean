import Recon.Proof.KernelSignal
import Recon.Proof.KernelClose

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

/-- One field at a point beside a word: `PointInsert` for `m = 1`, with linear maps. -/
theorem one_of_insert (ins : PointInsert) {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ} (cl : Clauses T K) (rep : Rep K ω)
    (l : Word T.L) (sl : SepA (tests l)) : ∃ a : E4 → T.L →ₗ[ℂ] ℂ,
    (∀ U (h : Test), SepA (h :: tests l) → ω ((U, h) :: l) = ∫ x : E4, a x U * h x) ∧
    ∀ x, (∀ f ∈ tests l, x ∉ tsupport f) → ∀ U, ∀ e : ℕ → Test, ShrinksTo x e → Tendsto (fun j => ω ((U, e j) :: l)) atTop (𝓝 (a x U)) := by
  obtain ⟨G, -, -, G3, G4⟩ := ins T K ω cl rep 1 l sl
  have up (V W : T.L) : update (fun _ : Fin 1 => W) 0 V = fun _ => V := by funext i; fin_cases i; simp
  let a (x : E4) : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun U => G (fun _ => x) fun _ => U
      map_add' := fun U V => by have := (G fun _ => x).map_update_add (fun _ => 0) 0 U V; rwa [up, up, up] at this
      map_smul' := fun c U => by have := (G fun _ => x).map_update_smul (fun _ => 0) 0 c U; rwa [up, up] at this }
  refine ⟨a, fun U h s => ?_, fun x hx U e he => ?_⟩
  · have k := G3 (fun _ => U) (fun _ => h) (by simpa [List.ofFn_succ, tests] using s)
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, Finset.univ_unique, Finset.prod_singleton] at k
    rw [k]
    have mp := (volume_preserving_funUnique (Fin 1) E4).integral_comp' (g := fun x => a x U * h x)
    rw [← mp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : (fun _ : Fin 1 => x 0) = x := by funext i; fin_cases i; rfl
    change G x _ * _ = G (fun _ => x 0) _ * _
    rw [this]; rfl
  · simpa [List.ofFn_succ] using G4 (fun _ => x) ⟨injective_of_subsingleton _, fun _ => hx⟩ (fun _ => U) (fun _ => e) fun _ => he

/-- N7. -/
theorem words_pass (ins : PointInsert) : WordsPass := by
  intro T K ω b cl rep o δ κ r D D' V W δ0 r0 mem hc hw c hn l sl hl
  obtain ⟨a, -, ha⟩ := one_of_insert ins cl rep l sl
  obtain ⟨C, ρ, ρ0, h⟩ := hw l sl hl
  obtain ⟨C', hC'⟩ := hc (a 0)
  have self : Turned T 1 1 l l := List.forall₂_same.2 fun p _ => ⟨by change _ = T.rot 1 _; simp, fun x x' e => by
    rw [euc_inj (x := x') (y := x) (by simpa using e)]⟩
  refine ⟨C + C', min ρ r, lt_min ρ0 r0, fun x y hp f g e hf hg he s s0 => ?_⟩
  have h1 := h 1 1 (one_mem (unitary M2)) (one_mem (unitary M2)) l self x y
    ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ f g e hf hg he (s / 3) (by positivity)
  have n0 := ((hn x y hp.1 f g hf hg).mul_const (ω l)).sub_const (c x y * ω l)
  have m0 := (ha 0 hl (D' x y V W) e he).sub (ha 0 hl (D x y V W) e he)
  rw [sub_self] at n0
  have n1 := (tendsto_zero_iff_norm_tendsto_zero.1 n0).eventually (gt_mem_nhds (show (0 : ℝ) < s / 3 by positivity))
  have m1 := m0.norm.eventually (gt_mem_nhds (show ‖a 0 (D' x y V W) - a 0 (D x y V W)‖ < C' * dist x y ^ δ + s / 3 by
    have := hC' x y ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩
    rw [map_sub] at this; rw [norm_sub_rev]; linarith))
  filter_upwards [h1, n1, m1] with j a b d
  have k : ω ((V, f j) :: (W, g j) :: l) - c x y * ω l - ω ((D x y V W, e j) :: l) =
      (ω ((V, f j) :: (W, g j) :: l) - ω [(V, f j), (W, g j)] * ω l - ω ((D' x y V W, e j) :: l)) +
      (ω [(V, f j), (W, g j)] * ω l - c x y * ω l) + (ω ((D' x y V W, e j) :: l) - ω ((D x y V W, e j) :: l)) := by ring
  rw [k]
  refine (norm_add₃_le).trans ?_
  linarith

/-- N2. -/
theorem separating_words (ins : PointInsert) : SeparatingWords := by
  intro T K ω b cl rep o
  let Good := {l : Word T.L // SepA (tests l) ∧ ∀ f ∈ tests l, (0 : E4) ∉ tsupport f}
  choose a a1 a2 using fun l : Good => one_of_insert ins cl rep l.1 l.2.1
  -- the functionals at `0` separate all labels
  have sepa (U : T.L) (h : ∀ l : Good, a l 0 U = 0) : U = 0 := by
    by_contra ne
    obtain ⟨g, l, s, nz⟩ := separating cl rep U ne
    have s' : SepA (g :: tests l) := s
    have sl : SepA (tests l) := ⟨fun f hf => s'.1 f (List.mem_cons_of_mem _ hf), (List.pairwise_cons.1 s'.2).2⟩
    obtain ⟨c, c1, c2⟩ := one_of_insert ins cl rep l sl
    refine nz ((c1 U g s').trans ?_)
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport (g : E4 → ℂ)
    swap
    · simp [image_eq_zero_of_nmem_tsupport hy]
    have free : ∀ f ∈ tests l, y ∉ tsupport f := fun f hf k => Set.disjoint_left.1 ((List.pairwise_cons.1 s'.2).1 f hf) hy k
    -- translate by `-y`
    let l' : Word T.L := l.map fun p => (p.1, p.2.compSubConstCLM ℂ (-y))
    have v (f : Test) (x) : (f.compSubConstCLM ℂ (-y) : Test) (x + -y) = f x := by simp
    have v' (f : Test) : ((f.compSubConstCLM ℂ (-y) : Test) : E4 → ℂ) = f ∘ fun x => x + y := by funext x; simp
    have ts (f : Test) : tsupport ((f.compSubConstCLM ℂ (-y) : Test) : E4 → ℂ) ⊆ (fun x => x + y) ⁻¹' tsupport (f : E4 → ℂ) := by
      rw [v']; exact FieldNodes.tsupport_preimage f (by fun_prop)
    have cp (f : Test) (h : HasCompactSupport f) : HasCompactSupport (f.compSubConstCLM ℂ (-y) : Test) := by
      rw [v']; exact h.comp_homeomorph (Homeomorph.addRight y)
    have te : tests l' = (tests l).map fun f => f.compSubConstCLM ℂ (-y) := by simp [tests, l']
    have sl' : SepA (tests l') := by
      rw [te]
      refine ⟨fun f hf => ?_, List.pairwise_map.2 (sl.2.imp fun {f g} d => ?_)⟩
      · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf; exact cp f' (sl.1 f' hf')
      · exact Set.disjoint_left.2 fun x p q => Set.disjoint_left.1 d (ts f p) (ts g q)
    have fr' : ∀ f ∈ tests l', (0 : E4) ∉ tsupport f := by
      rw [te]; intro f hf
      obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
      exact fun k => free f' hf' (by simpa using ts f' k)
    obtain ⟨e, he⟩ := exists_shrinks y
    have he' : ShrinksTo 0 fun j => ((e j).compSubConstCLM ℂ (-y) : Test) := fun n => by
      obtain ⟨p, q, r⟩ := he n
      refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
      · rw [show ((e n).compSubConstCLM ℂ (-y) : Test) x = e n (x + y) by simp]; exact p _
      · rw [← q, v']; exact integral_add_right_eq_self (fun x => e n x) y
      · have := r (ts _ hx); simpa [dist_eq_norm] using this
    have lim := a2 ⟨l', sl', fr'⟩ 0 fr' U _ he'
    have lim' := c2 y free U e he
    rw [h] at lim
    have eq : c y U = 0 := by
      refine tendsto_nhds_unique lim' (lim.congr' ?_)
      filter_upwards [sep_one sl he free, sep_one sl' he' fr'] with j s1 s2
      refine (rules cl rep).translate (-y) ((U, e j) :: l) _ (.cons ⟨rfl, v (e j)⟩ ?_) s1 s2
      simp only [l', List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun p _ => ⟨rfl, v p.2⟩
    simp [eq]
  obtain ⟨d, e, f, he, xe⟩ := NeutralExp.Avg.coords b o
  haveI := b.dim_finite o
  -- hence they span the dual of `dim o`
  let r (l : Good) : Module.Dual ℂ (T.dim o) := (a l 0).comp (T.dim o).subtype
  have top : Submodule.span ℂ (Set.range r) = ⊤ := by
    have co : (Submodule.span ℂ (Set.range r)).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext (sepa _ fun l => ?_)
      exact (Submodule.mem_dualCoannihilator u).1 hu (r l) (Submodule.subset_span ⟨l, rfl⟩)
    have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range r))
    rw [← this, co, Submodule.dualAnnihilator_bot]
  have cof (i : Fin d) : ∃ c : Good →₀ ℂ, c.sum (fun l z => z • r l) = (f i).comp (T.dim o).subtype :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (top ▸ Submodule.mem_top)
  choose c hc using cof
  classical
  let s : Finset Good := Finset.univ.biUnion fun i => (c i).support
  let w : Fin s.card → Good := fun j => (s.equivFin.symm j).1
  refine ⟨s.card, fun j => (w j).1, fun j => ∑ i, c i (w j) • e i, fun j => a (w j) 0,
    fun j => ⟨(w j).2.1, (w j).2.2, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i)⟩,
    fun j U ε hε => a2 (w j) 0 (w j).2.2 U ε hε, fun U hU => ?_⟩
  have fi (i) : f i U = ∑ l ∈ s, c i l * a l 0 U := by
    have := LinearMap.congr_fun (hc i) ⟨U, hU⟩
    rw [Finsupp.sum_of_support_subset (c i) (s := s) (fun l hl => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hl⟩) _ (by simp)] at this
    simpa [r, LinearMap.sum_apply] using this.symm
  have tr : ∑ j, a (w j) 0 U • ∑ i, c i (w j) • e i = ∑ l ∈ s, a l 0 U • ∑ i, c i l • e i := by
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv s.equivFin.symm _ _ fun j => rfl
  rw [tr]
  conv_rhs => rw [xe U hU]
  simp only [fi, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- The leaf from the one node that is left. -/
theorem regularKernel_of_insert (ins : PointInsert) : RegularKernel :=
  regularKernel_of (number_of_insert ins)
    (regularCoeff_of (separating_words ins) mean_continuous (signal_of_insert ins) phi_continuous mean_linear mean_covariant turned_close mean_close)
    close_all growth_pass (words_pass ins) energy_pass

end Recon.Regular
#print axioms Recon.Regular.regularKernel_of_insert
