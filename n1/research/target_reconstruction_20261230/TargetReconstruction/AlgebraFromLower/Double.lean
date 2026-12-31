import TargetReconstruction.AlgebraFromLower.Nodes
import TargetReconstruction.Cone.WordsBase

/-! # Two nested fluxes around a word -/

namespace TargetReconstruction.LowerAlgebra
open TargetReconstruction.Lower
open TargetReconstruction.Words (der)

namespace A_Double

variable {V : Type} {u w u' z : Word V} {χ χ₁ χ₂ : Test}

/-- The shell derivative can be added to the front of the word. -/
theorem prepend (hd : Disjoined (u ++ w ++ u')) (h : Shell χ w (u ++ u'))
    (a : V) (μ : Fin 4) : Disjoined ((a, der μ χ) :: (u ++ w ++ u')) := by
  have sub := Passage.derSub μ χ
  refine (Passage.slot (p := []) (s := u ++ w ++ u') (e := (a, der μ χ))).mpr
    ⟨hd, IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) sub, ?_⟩
  intro e he
  simp only [List.nil_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact (h.off e (List.mem_append_left _ he)).mono_left sub
  · exact (Passage.zoneDer χ μ).symm.mono_right fun x hx =>
      mem_interior_iff_mem_nhds.mpr (h.one e he x hx)
  · exact (h.off e (List.mem_append_right _ he)).mono_left sub

theorem apart (h : Nested χ₁ χ₂ w u) (μ : Fin 4) :
    Disjoint (tsupport χ₂) (tsupport (der μ χ₁)) :=
  (Passage.zoneDer χ₁ μ).mono_left fun x hx => mem_interior_iff_mem_nhds.mpr (h.one x hx)

theorem innerShell (h : Nested χ₁ χ₂ w (u ++ u')) (a : V) (μ : Fin 4) :
    Shell χ₂ w (((a, der μ χ₁) :: u) ++ u') := by
  refine ⟨⟨h.inner.compact, h.inner.one, ?_⟩, h.inner.real⟩
  rw [List.cons_append, List.forall_mem_cons]
  exact ⟨apart h μ, h.inner.off⟩

theorem both (hd : Disjoined (u ++ w ++ u')) (h : Nested χ₁ χ₂ w (u ++ u'))
    (a b : V) (μ ν : Fin 4) :
    Disjoined ((a, der μ χ₁) :: (b, der ν χ₂) :: (u ++ w ++ u')) := by
  have ho := prepend hd h.outer a μ
  have hi := prepend hd h.inner b ν
  refine ⟨List.forall_mem_cons.mpr ⟨ho.1 _ List.mem_cons_self, hi.1⟩,
    List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨?_, (List.pairwise_cons.mp ho.2).1⟩, hi.2⟩⟩
  exact (apart h μ).symm.mono_right (Passage.derSub ν χ₂)

/-- Only the test functions matter for separation. -/
theorem sameTests (hd : Disjoined w) (eq : z.map Prod.snd = w.map Prod.snd) : Disjoined z := by
  have hc : ∀ f ∈ w.map Prod.snd, HasCompactSupport f := List.forall_mem_map.mpr hd.1
  have hp : (w.map Prod.snd).Pairwise (fun f g : Test => Disjoint (tsupport f) (tsupport g)) :=
    List.pairwise_map.mpr hd.2
  rw [← eq] at hc hp
  rw [List.forall_mem_map] at hc
  rw [List.pairwise_map] at hp
  exact ⟨hc, hp⟩

/-- Sum the outer flux separately for every inner hit, keeping multiplicities. -/
theorem sumHits (l : List (Word V)) (F : Fin 4 → Word V → ℂ) (g : Word V → List (Word V))
    (L : Word V → ℂ) (hf : ∀ z ∈ l, ∑ μ, wt μ * F μ z = ((g z).map L).sum) :
    (∑ μ, wt μ * (l.map (F μ)).sum) = ((l.flatMap g).map L).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [hf z List.mem_cons_self, ih fun t ht => hf t (List.mem_cons_of_mem _ ht)]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {W : Word V → ℂ}
  {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V} {J K : Fin 4 → V} {D D' : V →ₗ[ℂ] V}

theorem hitTests (hz : z ∈ hits o D w) : z.map Prod.snd = w.map Prod.snd := by
  induction w generalizing z with
  | nil => simp [hits] at hz
  | cons e w ih =>
    obtain ⟨a,f⟩ := e
    rw [hits, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    simp only [List.map_cons, ih ht]

theorem afterHit (hd : Disjoined (u ++ w ++ u')) (h : Shell χ w (u ++ u'))
    (hz : z ∈ hits o D w) :
    Disjoined (parW o u ++ z ++ u') ∧ Shell χ z (parW o u ++ u') := by
  have eq := hitTests hz
  have ep : (parW o u).map Prod.snd = u.map Prod.snd := by
    simp [parW, List.map_map, Function.comp_def]
  refine ⟨sameTests hd (by simp only [List.map_append, eq, ep]),
    ⟨h.compact, ?_, ?_⟩, h.real⟩
  · intro e he
    have hm : e.2 ∈ w.map Prod.snd := eq ▸ List.mem_map_of_mem he
    obtain ⟨a,ha,heq⟩ := List.mem_map.mp hm
    rw [← heq]
    exact h.one a ha
  · intro e he
    have hm : e.2 ∈ (parW o u ++ u').map Prod.snd := List.mem_map_of_mem he
    rw [List.map_append, ep, ← List.map_append] at hm
    obtain ⟨a,ha,heq⟩ := List.mem_map.mp hm
    rw [← heq]
    exact h.off a ha

theorem parTwice (o : Ops V) (u : Word V) : parW o (parW o u) = u := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    change (o.par (o.par e.1), e.2) :: parW o (parW o u) = e :: u
    rw [Cone.Words.twice, ih]

theorem oddHead (c : Calc o W G d) {a : V} {f : Test} (ha : IsNull G (o.par a + a))
    (hd : Disjoined ((o.par a, f) :: w)) :
    W ((o.par a, f) :: w) = -W ((a, f) :: w) := by
  have hl := c.laws.linear_label [] w 1 (o.par a) a f hd
  have hn := c.zero _ ha [] w f (relabel (u := []) (a := o.par a) hd)
  rw [one_smul, one_mul, hn] at hl
  exact eq_neg_of_add_eq_zero_left hl.symm

/-- Exchange the currents and apply the inner flux law. -/
theorem innerSum (c : Calc o W G d) (j : Carrier o G d J D) (k : Carrier o G d K D')
    (fk : WordFlux o W K D') (hd : Disjoined (u ++ w ++ u'))
    (h : Nested χ₁ χ₂ w (u ++ u')) (μ : Fin 4) :
    (∑ ν, wt μ * wt ν * W ((J μ, der μ χ₁) :: (K ν, der ν χ₂) :: (u ++ w ++ u'))) =
      wt μ * ((hits o D' w).map fun z =>
        W ((o.par (J μ), der μ χ₁) :: (parW o u ++ z ++ u'))).sum := by
  have hf := fk ((J μ, der μ χ₁) :: u) w u' χ₂ (prepend hd h.outer _ μ)
    (innerShell h _ μ)
  refine Eq.trans ?_ (congrArg (wt μ * ·) hf)
  rw [shellFlux, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [c.swap _ _ _ _ _ (j.odd μ) (k.odd ν) (both hd h _ _ μ ν), mul_neg, mul_assoc]
  rfl

end A_Double

open A_Double in
theorem doubleNode : DoubleNode := by
  intro V _ _ o W G d J K D D' c j k fj fk u w u' χ₁ χ₂ hd h
  unfold nested
  simp_rw [innerSum c j k fk hd h]
  refine sumHits (hits o D' w)
    (fun μ z => W ((o.par (J μ), der μ χ₁) :: (parW o u ++ z ++ u')))
    (hits o D) (fun z => W (u ++ z ++ u')) ?_
  intro z hz
  obtain ⟨hdz,hs⟩ := afterHit hd h.outer hz
  have hf := fj (parW o u) z u' χ₁ hdz hs
  rw [parTwice] at hf
  rw [← hf, shellFlux, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [oddHead c (j.odd μ) (prepend hdz hs _ μ), mul_neg]

end TargetReconstruction.LowerAlgebra
