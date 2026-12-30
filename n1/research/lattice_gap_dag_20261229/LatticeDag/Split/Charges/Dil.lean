import LatticeDag.Split.Charges.Flow

/-!
# The flux of the dilation current around two fields

The step from (24) to (30) in OA `overlap_supercharge_algebra_dec25.md`: the flux around two fields is the sum of the fluxes around each, because
`Σ_ν x_ν Θ_μν` is conserved.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Decay

open LatticeDag.Xi LatticeDag.Charges LatticeDag.WardLabels

variable {T : Theory}

/-- (24) with `ξ(x) = x` for one field `u` beside one other field `v`: the flux of `Σ_ν x_ν Θ_μν` around `u` is `x·∂u + Δu`. Fields have mean zero, so
with one other field the connected value of (24) is the value. -/
def Dilates (T : Theory) (ω : Word T.L → ℂ) (u Δu : T.L) : Prop :=
  ∀ (v : T.L) (g h F : Test), SepA [g, h] → Cut g F → Disjoint (tsupport F) (tsupport h) →
    ∑ μ, ∑ ν, ω [(T.Θ μ ν, xT ν (partialT μ F)), (u, g), (v, h)] = -∑ ν, ω [(u, partialT ν (xT ν g)), (v, h)] + ω [(Δu, g), (v, h)]

theorem partial_xT (μ ν : Fin 4) (f : Test) : partialT μ (xT ν f) = (if μ = ν then 1 else 0 : ℂ) • f + xT ν (partialT μ f) := by
  ext x
  have d : HasFDerivAt (xT ν f : E4 → ℂ) ((x ν : ℂ) • fderiv ℝ f x + (Complex.ofRealCLM.comp (EuclideanSpace.proj ν : E4 →L[ℝ] ℝ)).smulRight (f x)) x := by
    have e : (xT ν f : E4 → ℂ) = fun x => ((x ν : ℝ) : ℂ) * f x := funext fun x => xT_apply ν f x
    rw [e]
    refine ((Complex.ofRealCLM.comp (EuclideanSpace.proj ν : E4 →L[ℝ] ℝ)).hasFDerivAt.mul (f.differentiableAt.hasFDerivAt)).congr_fderiv ?_
    ext v; simp [mul_comm]
  change fderiv ℝ (xT ν f : E4 → ℂ) x (EuclideanSpace.single μ 1) = (if μ = ν then 1 else 0 : ℂ) * f x + xT ν (partialT μ f) x
  rw [d.fderiv, xT_apply]
  change (x ν : ℂ) * fderiv ℝ f x (EuclideanSpace.single μ 1) + _ = _ + (x ν : ℂ) * fderiv ℝ f x (EuclideanSpace.single μ 1)
  rw [add_comm]; congr 1
  by_cases h : μ = ν
  · subst h; simp
  · simp [h, Ne.symm h]

theorem sep_sub {f g : Test} {l : List Test} (h : tsupport f ⊆ tsupport g) (s : SepA (g :: l)) : SepA (f :: l) := by
  obtain ⟨a, b, c⟩ := WardLabels.sepA_cons.1 s
  exact WardLabels.sepA_cons.2 ⟨a.of_isClosed_subset (isClosed_tsupport _) h, fun g hg => (b g hg).mono_left h, c⟩

theorem sepA_perm {l l' : List Test} (p : l.Perm l') (s : SepA l) : SepA l' :=
  ⟨fun f hf => s.1 f (p.mem_iff.2 hf), (p.pairwise_iff fun {_ _} h => h.symm).1 s.2⟩

section
variable {ω : Word T.L → ℂ} (L : Local T ω)
include L

theorem w_test {V : T.L} (c : ℂ) {f g : Test} {l : Word T.L} (sf : SepA (f :: tests l)) (sg : SepA (g :: tests l)) :
    ω ((V, c • f + g) :: l) = c * ω ((V, f) :: l) + ω ((V, g) :: l) := L.rules.test [] l V c f g sf sg

theorem w_test_add {V : T.L} {f g : Test} {l : Word T.L} (sf : SepA (f :: tests l)) (sg : SepA (g :: tests l)) :
    ω ((V, f + g) :: l) = ω ((V, f) :: l) + ω ((V, g) :: l) := by simpa using w_test L (V := V) 1 sf sg

theorem w_test0 {V : T.L} {g : Test} {l : Word T.L} (sg : SepA (g :: tests l)) : ω ((V, (0 : Test)) :: l) = 0 := by
  have z : SepA ((0 : Test) :: tests l) := sep_sub (by
    rw [show tsupport (0 : Test) = ∅ from tsupport_eq_empty_iff.2 rfl]; exact Set.empty_subset _) sg
  have := w_test_add L (V := V) z z
  rw [add_zero] at this
  linear_combination -this

theorem w_test_sum4 {V : T.L} {f : Fin 4 → Test} {l : Word T.L} (g : Test) (s : SepA (g :: tests l)) (sub : ∀ ν, tsupport (f ν) ⊆ tsupport g) :
    ω ((V, ∑ ν, f ν) :: l) = ∑ ν, ω ((V, f ν) :: l) := by
  have m {f f' : Test} (h : tsupport f ⊆ tsupport g) (h' : tsupport f' ⊆ tsupport g) : tsupport (f + f' : Test) ⊆ tsupport g :=
    (tsupport_sum f f').trans (Set.union_subset h h')
  simp only [Fin.sum_univ_four]
  rw [w_test_add L (sep_sub (m (m (sub _) (sub _)) (sub _)) s) (sep_sub (sub _) s), w_test_add L (sep_sub (m (sub _) (sub _)) s) (sep_sub (sub _) s),
    w_test_add L (sep_sub (sub _) s) (sep_sub (sub _) s)]

/-- Where there is no field there is no flux. -/
theorem noflux (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (tr : ∑ μ, T.Θ μ μ = 0) {H : Test} {l : Word T.L} (s : SepA (H :: tests l)) :
    ∑ μ, ∑ ν, ω ((T.Θ μ ν, xT ν (partialT μ H)) :: l) = 0 := by
  have sx (ν) : SepA (xT ν H :: tests l) := sep_sub (xT_support ν H) s
  have e (μ ν) : ω ((T.Θ μ ν, xT ν (partialT μ H)) :: l) = -ω ((T.der μ (T.Θ μ ν), xT ν H) :: l) - (if μ = ν then 1 else 0) * ω ((T.Θ μ ν, H) :: l) := by
    rw [w_der L μ (sx ν), partial_xT, w_test L _ s (sep_sub ((xT_support _ _).trans (partial_support _ _)) s)]; ring
  simp only [e, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← w_sum L _ _ s, tr, w_zero L s, Finset.sum_comm]
  simp only [Finset.sum_neg_distrib, ← w_sum L _ _ (sx _), cons, w_zero L (sx _), Finset.sum_const_zero, neg_zero, sub_zero]

theorem euler_sum {u : T.L} {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) :
    ∑ ν, ω ((u, partialT ν (xT ν g)) :: l) = 4 * ω ((u, g) :: l) + ω ((u, eul g) :: l) := by
  have sp (ν) : tsupport (xT ν (partialT ν g)) ⊆ tsupport g := (xT_support _ _).trans (partial_support _ _)
  have e (ν) : ω ((u, partialT ν (xT ν g)) :: l) = ω ((u, g) :: l) + ω ((u, xT ν (partialT ν g)) :: l) := by
    rw [partial_xT, if_pos rfl, w_test L _ s (sep_sub (sp ν) s), one_mul]
  simp only [e, Finset.sum_add_distrib, eul]
  rw [w_test_sum4 L g s sp]; simp

theorem swap {u v : T.L} (h : T.par u = u) {f g : Test} (s : SepA [f, g]) : ω [(u, f), (v, g)] = ω [(v, g), (u, f)] :=
  L.rules.even [] [] u v f g s h

/-- **(30).** -/
theorem pair (cons : ∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0) (tr : ∑ μ, T.Θ μ μ = 0) {u u' v v' : T.L} (pu : T.par u = u)
    (d : Dilates T ω u ((3 : ℂ) • u + v)) (d' : Dilates T ω u' ((3 : ℂ) • u' + v')) {f g F : Test} (s : SepA [f, g]) (cf : Cut f F) (cg : Cut g F) :
    ∑ μ, ∑ ν, ω [(T.Θ μ ν, xT ν (partialT μ F)), (u, f), (u', g)] =
      -2 * ω [(u, f), (u', g)] - (ω [(u, eul f), (u', g)] + ω [(u, f), (u', eul g)]) + (ω [(v, f), (u', g)] + ω [(u, f), (v', g)]) := by
  obtain ⟨hf, hg, dis⟩ := sepA_two.1 s
  obtain ⟨cF, O, hO, sO, one⟩ := id cf
  obtain ⟨-, O', hO', sO', one'⟩ := id cg
  have s' : SepA [g, f] := sepA_two.2 ⟨hg, hf, dis.symm⟩
  obtain ⟨F₁, c₁, t₁⟩ := cut_in f hf (hO.inter (isClosed_tsupport g).isOpen_compl) fun x hx => ⟨sO hx, Set.disjoint_left.1 dis hx⟩
  obtain ⟨F₂, c₂, t₂⟩ := cut_in g hg (hO'.inter (isClosed_tsupport F₁).isOpen_compl) fun x hx => ⟨sO' hx, fun h => (t₁ h).2 hx⟩
  have d1 : Disjoint (tsupport F₁) (tsupport g) := Set.disjoint_left.2 fun x hx => (t₁ hx).2
  have d12 : Disjoint (tsupport F₂) (tsupport F₁) := Set.disjoint_left.2 fun x hx => (t₂ hx).2
  have cut_sub {g F : Test} (c : Cut g F) : tsupport g ⊆ tsupport F := fun x hx => by
    obtain ⟨-, O, -, sO, one⟩ := c
    exact subset_tsupport _ (by rw [mem_support, one x (sO hx)]; exact one_ne_zero)
  have d2 : Disjoint (tsupport F₂) (tsupport f) := d12.mono_right (cut_sub c₁)
  set H := F + ((-1 : ℂ) • F₁ + (-1 : ℂ) • F₂) with hH
  have val (x : E4) : H x = F x - F₁ x - F₂ x := by change F x + ((-1 : ℂ) * F₁ x + (-1 : ℂ) * F₂ x) = _; ring
  have ss (F : Test) : tsupport ((-1 : ℂ) • F : Test) ⊆ tsupport F := closure_mono (support_const_smul_subset _ _)
  have cH : HasCompactSupport H := (cF.isCompact.union (c₁.1.isCompact.union c₂.1.isCompact)).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_sum _ _).trans (Set.union_subset_union_right _ ((tsupport_sum _ _).trans (Set.union_subset_union (ss _) (ss _)))))
  have off {f : Test} {W : Set E4} (hW : IsOpen W) (sW : tsupport f ⊆ W) (z : ∀ x ∈ W, H x = 0) : Disjoint (tsupport H) (tsupport f) :=
    (Set.disjoint_left.2 fun x hx hxW => (not_mem_tsupport_iff_eventuallyEq.2 (Filter.eventuallyEq_of_mem (hW.mem_nhds hxW) z)) hx).mono_right sW
  have Hf : Disjoint (tsupport H) (tsupport f) := by
    obtain ⟨-, O₁, hO₁, sO₁, one₁⟩ := id c₁
    refine off ((hO.inter hO₁).inter (isClosed_tsupport F₂).isOpen_compl) (fun x hx => ⟨⟨sO hx, sO₁ hx⟩, Set.disjoint_right.1 d2 hx⟩) fun x hx => ?_
    rw [val, one x hx.1.1, one₁ x hx.1.2, image_eq_zero_of_nmem_tsupport hx.2]; ring
  have Hg : Disjoint (tsupport H) (tsupport g) := by
    obtain ⟨-, O₂, hO₂, sO₂, one₂⟩ := id c₂
    refine off ((hO'.inter hO₂).inter (isClosed_tsupport F₁).isOpen_compl) (fun x hx => ⟨⟨sO' hx, sO₂ hx⟩, Set.disjoint_right.1 d1 hx⟩) fun x hx => ?_
    rw [val, one' x hx.1.1, one₂ x hx.1.2, image_eq_zero_of_nmem_tsupport hx.2]; ring
  let l : Word T.L := [(u, f), (u', g)]
  have sH : SepA (H :: tests l) := WardLabels.sepA_cons.2 ⟨cH, fun k hk => by
    simp only [l, tests, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact Hf
    · exact Hg, s⟩
  have xs (μ ν) (K : Test) : tsupport (xT ν (partialT μ K)) ⊆ tsupport (partialT μ K) := xT_support _ _
  have sx (μ ν) (K : Test) (h : SepA (partialT μ K :: tests l)) : SepA (xT ν (partialT μ K) :: tests l) := sep_sub (xs μ ν K) h
  have s1 (μ) : SepA (partialT μ F₁ :: tests l) := WardLabels.sepA_cons.2 ⟨c₁.compact μ, fun k hk => by
    simp only [l, tests, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact c₁.shell μ
    · exact d1.mono_left (partial_support μ F₁), s⟩
  have s2 (μ) : SepA (partialT μ F₂ :: tests l) := WardLabels.sepA_cons.2 ⟨c₂.compact μ, fun k hk => by
    simp only [l, tests, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact d2.mono_left (partial_support μ F₂)
    · exact c₂.shell μ, s⟩
  have split (μ ν) : ω ((T.Θ μ ν, xT ν (partialT μ F)) :: l) = ω ((T.Θ μ ν, xT ν (partialT μ H)) :: l) +
      (ω ((T.Θ μ ν, xT ν (partialT μ F₁)) :: l) + ω ((T.Θ μ ν, xT ν (partialT μ F₂)) :: l)) := by
    have e : xT ν (partialT μ F) = (1 : ℂ) • xT ν (partialT μ F₁) + ((1 : ℂ) • xT ν (partialT μ F₂) + xT ν (partialT μ H)) := by
      rw [hH, partial_add, partial_add, partial_smul, partial_smul]
      simp only [map_add, map_smul]
      module
    have a := sx μ ν H (sep_partial μ sH)
    have b := sx μ ν F₂ (s2 μ)
    have c := sx μ ν F₁ (s1 μ)
    have bc : SepA (((1 : ℂ) • xT ν (partialT μ F₂) + xT ν (partialT μ H) : Test) :: tests l) := by
      obtain ⟨a1, a2, a3⟩ := WardLabels.sepA_cons.1 a
      obtain ⟨b1, b2, b3⟩ := WardLabels.sepA_cons.1 b
      have sub := (tsupport_sum ((1 : ℂ) • xT ν (partialT μ F₂)) (xT ν (partialT μ H))).trans
        (Set.union_subset_union_left _ (closure_mono (support_const_smul_subset _ _)))
      exact WardLabels.sepA_cons.2 ⟨(b1.isCompact.union a1.isCompact).of_isClosed_subset (isClosed_tsupport _) sub,
        fun k hk => ((b2 k hk).union_left (a2 k hk)).mono_left sub, a3⟩
    rw [e, w_test L _ c bc, w_test L _ b a]; ring
  have A := d u' f g F₁ s c₁ d1
  have B := d' u g f F₂ s' c₂ d2
  have B' (μ ν) : ω ((T.Θ μ ν, xT ν (partialT μ F₂)) :: l) = ω [(T.Θ μ ν, xT ν (partialT μ F₂)), (u', g), (u, f)] :=
    L.rules.even [(T.Θ μ ν, xT ν (partialT μ F₂))] [] u u' f g (sx μ ν F₂ (s2 μ)) pu
  rw [euler_sum L (g := f) (l := [(u', g)]) s] at A
  rw [euler_sum L (g := g) (l := [(u, f)]) s'] at B
  rw [w_add L (g := f) (l := [(u', g)]) s, w_smul L _ (g := f) (l := [(u', g)]) s] at A
  rw [w_add L (g := g) (l := [(u, f)]) s', w_smul L _ (g := g) (l := [(u, f)]) s'] at B
  have seg : SepA [f, eul g] := sepA_two.2 ⟨hf, hg.of_isClosed_subset (isClosed_tsupport _) (eul_support g), dis.mono_right (eul_support g)⟩
  rw [← swap L pu s, ← swap L pu seg, ← swap L pu s] at B
  have N := noflux L cons tr sH
  change ∑ μ, ∑ ν, ω ((T.Θ μ ν, xT ν (partialT μ F)) :: l) = _
  simp only [split, Finset.sum_add_distrib, N]
  simp only [B', l]
  rw [A, B]; ring

end

end LatticeDag.Decay
