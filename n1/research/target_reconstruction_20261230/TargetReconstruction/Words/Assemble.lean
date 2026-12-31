import TargetReconstruction.Words.AssembleA

/-!
On disjoint supports, the difference between the smeared word and the integral
is additive in each test function. Split the tests into small pieces so that
one local kernel computes each remaining integral.
-/

namespace TargetReconstruction.Words
open Complex MeasureTheory Filter Paper TargetReconstruction.Periodic
open scoped Topology ContDiff SchwartzMap
noncomputable section
namespace Assembly

variable {V : Type} {k : ℕ} {v : Fin k → V} {f g : Fin k → Test}

def box (f : Fin k → Test) := Set.univ.pi fun j => tsupport (f j)

def Below (f g : Fin k → Test) := ∀ i, tsupport (g i) ⊆ tsupport (f i)

theorem compact (h : Disjoined (word v f)) (i : Fin k) : HasCompactSupport (f i) :=
  h.1 (v i, f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem compact_box (h : Disjoined (word v f)) : IsCompact (box f) :=
  isCompact_univ_pi fun i => (compact h i).isCompact

theorem injective (h : Disjoined (word v f)) {x} (hx : x ∈ box f) : Function.Injective x := by
  have hm := Set.mem_univ_pi.mp hx
  have hn (i j : Fin k) (hij : i < j) : x i ≠ x j := by
    intro he
    exact Set.disjoint_left.mp (List.pairwise_ofFn.mp h.2 hij) (hm i) (he.symm ▸ hm j)
  intro i j he
  exact le_antisymm (le_of_not_gt fun hij => hn j i hij he.symm)
    (le_of_not_gt fun hij => hn i j hij he)

theorem restrict (h : Disjoined (word v f)) (hg : Below f g) : Disjoined (word v g) := by
  refine ⟨?_, List.pairwise_ofFn.mpr fun {i j} hij =>
    Disjoint.mono (hg i) (hg j) (List.pairwise_ofFn.mp h.2 hij)⟩
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact (compact h i).isCompact.of_isClosed_subset (isClosed_tsupport _) (hg i)

theorem below_update (hg : Below f g) {i : Fin k} {a : Test} (ha : tsupport a ⊆ tsupport (f i)) :
    Below f (Function.update g i a) := by
  intro j
  by_cases h : j = i
  · simpa [h] using ha
  · simpa [h] using hg j

theorem mem_box {x : Fin k → Space} (hp : (∏ j, f j (x j)) ≠ 0) : x ∈ box f :=
  Set.mem_univ_pi.mpr fun j => subset_tsupport _ (Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ _))

variable [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}

def integrand (W : Word V → ℂ) (v : Fin k → V) (f : Fin k → Test) (x : Fin k → Space) :=
  (∏ j, f j (x j)) * pointsOf W k x v

def diff (W : Word V → ℂ) (v : Fin k → V) (f : Fin k → Test) :=
  W (word v f) - ∫ x, integrand W v f x

theorem integrable (laws : SmearedLaws W) (loc : LocalKernels W) (h : Disjoined (word v f)) :
    Integrable (integrand W v f) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := box f) ?_).mp
  · have cp : Continuous (fun x : Fin k → Space => ∏ j, f j (x j)) :=
      continuous_finsetProd _ fun j _ => (f j).continuous.comp (continuous_apply j)
    exact (cp.continuousOn.mul ((smooth laws loc k v).continuousOn.mono
      (fun _ hx => injective h hx))).integrableOn_compact (compact_box h)
  · exact fun _ hx => mem_box (left_ne_zero_of_mul hx)

theorem product_update (f : Fin k → Test) (x : Fin k → Space) (i : Fin k) (a : Test) :
    (∏ j, Function.update f i a j (x j)) =
    a (x i) * ∏ j ∈ Finset.univ \ {i}, f j (x j) := by
  rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun j => f j (x j)) (a (x i))]
  apply Finset.prod_congr rfl
  intro j _
  by_cases he : j = i <;> simp [he]

theorem diff_add (laws : SmearedLaws W) (loc : LocalKernels W)
    (i : Fin k) (a b : Test)
    (ha : Disjoined (word v (Function.update g i a)))
    (hb : Disjoined (word v (Function.update g i b))) :
    diff W v (Function.update g i (a + b)) =
      diff W v (Function.update g i a) + diff W v (Function.update g i b) := by
  have hw : W (word v (Function.update g i (a + b))) =
      W (word v (Function.update g i a)) + W (word v (Function.update g i b)) := by
    obtain ⟨u,u',hu⟩ := slot (fun c j => (v j, Function.update g i c j)) i
      (by intro c d j hj; simp [hj]) a
    change ∀ c, word v (Function.update g i c) = u ++ (v i,Function.update g i c i) :: u' at hu
    simp only [Function.update_self] at hu
    rw [hu] at ha hb
    simp only [hu]
    simpa only [one_smul,one_mul] using laws.linear_test u u' 1 _ _ _ ha hb
  have he : integrand W v (Function.update g i (a+b)) =
      fun x => integrand W v (Function.update g i a) x + integrand W v (Function.update g i b) x := by
    funext x
    simp only [integrand,product_update,add_apply,add_mul]
  unfold diff
  rw [hw, he, integral_add (integrable laws loc ha) (integrable laws loc hb)]
  ring

theorem diff_zero (laws : SmearedLaws W) (loc : LocalKernels W)
    (i : Fin k) (h : Disjoined (word v (Function.update g i 0))) :
    diff W v (Function.update g i 0) = 0 := by
  have he := diff_add laws loc i 0 0 h h
  rw [add_zero] at he
  exact add_left_cancel (by rw [add_zero]; exact he.symm)

theorem diff_sum (laws : SmearedLaws W) (loc : LocalKernels W)
    (hf : Disjoined (word v f)) (hg : Below f g) (i : Fin k)
    {n : ℕ} (p : Fin n → Test)
    (hp : ∀ j, tsupport (p j) ⊆ tsupport (f i))
    (hd : ∀ j, diff W v (Function.update g i (p j)) = 0) (s : Finset (Fin n)) :
    tsupport ⇑(∑ j ∈ s, p j) ⊆ tsupport (f i) ∧
    diff W v (Function.update g i (∑ j ∈ s, p j)) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hz : tsupport ⇑(0 : Test) ⊆ tsupport (f i) := by
      change tsupport (0 : Space → ℂ) ⊆ _
      rw [tsupport_zero]
      exact Set.empty_subset _
    exact ⟨hz,diff_zero laws loc i (restrict hf (below_update hg hz))⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine ⟨(tsupport_add ⇑(p j) ⇑(∑ l ∈ s, p l)).trans (Set.union_subset (hp j) ih.1),?_⟩
    rw [diff_add laws loc i _ _ (restrict hf (below_update hg (hp j)))
      (restrict hf (below_update hg ih.1)), hd j, ih.2, add_zero]

theorem cube_dist {a : ℝ} (ha : 0 < a) {x b : Space} (h : ∀ μ, |x μ - b μ| ≤ a) :
    dist x b ≤ 2*a := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 4, a^2 := by
      apply Finset.sum_le_sum
      intro μ _
      apply (sq_le_sq₀ (norm_nonneg _) ha.le).mpr
      simpa using h μ
    _ = _ := by simp; ring

def Small (δ : ℝ) (a : Test) := ∀ x ∈ tsupport a, ∀ y ∈ tsupport a, dist x y < δ

theorem split (sp : SplitNode) (laws : SmearedLaws W) (loc : LocalKernels W)
    (hf : Disjoined (word v f)) {δ : ℝ} (hδ : 0 < δ)
    (base : ∀ g, Below f g → (∀ j, Small δ (g j)) → diff W v g = 0)
    (s : Finset (Fin k)) :
    ∀ g, Below f g → (∀ j ∉ s, Small δ (g j)) → diff W v g = 0 := by
  induction s using Finset.induction_on with
  | empty => exact fun g hg hs => base g hg (fun j => hs j (Finset.notMem_empty _))
  | @insert i s hi ih =>
    intro g hg hs
    let a := min (δ/8) 1
    have ha : 0 < a := lt_min (by positivity) one_pos
    obtain ⟨_,_,_,_,hsplit⟩ := sp 0
    obtain ⟨n,b,p,he,hp,_⟩ :=
      hsplit _ (compact (restrict hf hg) i) a ha (min_le_right _ _)
    have hp' (j) := (hp j).1.trans (hg i)
    have hd (j) : diff W v (Function.update g i (p j)) = 0 := by
      apply ih _ (below_update hg (hp' j))
      intro l hl
      by_cases h : l = i
      · rw [h,Function.update_self]
        intro x hx y hy
        have hx' := cube_dist ha ((hp j).2 x hx)
        have hy' := cube_dist ha ((hp j).2 y hy)
        rw [dist_comm] at hy'
        have hle : a ≤ δ/8 := min_le_left _ _
        linarith [dist_triangle x (b j) y]
      · rw [Function.update_of_ne h]
        exact hs l (by simp [h,hl])
    have hsum := (diff_sum laws loc hf hg i p hp' hd Finset.univ).2
    rwa [← he,Function.update_eq_self] at hsum

theorem on_ball (laws : SmearedLaws W) (loc : LocalKernels W)
    (hg : Disjoined (word v g)) {y : Fin k → Space} {ρ : ℝ} (hr : 0 < ρ)
    {H : (Fin k → Space) → ℂ} (h : IsKernel y ρ (fun p => W (word v p)) H)
    (x : Fin k → Space) (hx : x ∈ box g) (hb : box g ⊆ Metric.ball y ρ) :
    diff W v g = 0 := by
  have hn : Near y ρ g := by
    intro i a ha
    have hu : Function.update x i a ∈ box g := by
      apply Set.mem_univ_pi.mpr
      intro j
      by_cases hj : j = i
      · simpa [hj] using ha
      · simpa [hj] using Set.mem_univ_pi.mp hx j
    have hd := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp (hb hu)) i
    rw [Function.update_self] at hd
    exact Metric.mem_closedBall.mpr hd.le
  apply sub_eq_zero.mpr
  refine (h.2 g hn).trans (integral_congr_ae (.of_forall fun z => ?_))
  unfold integrand
  by_cases hp : (∏ j, g j (z j)) = 0
  · simp only [hp,zero_mul]
  rw [agree laws loc hr h (hb (mem_box hp)) (injective hg (mem_box hp))]

theorem all_words (sp : SplitNode) (laws : SmearedLaws W) (loc : LocalKernels W)
    (hf : Disjoined (word v f)) : diff W v f = 0 := by
  choose r hr H h using fun y : box f => loc k y.val v (injective hf y.property)
  have cover : box f ⊆ ⋃ y : box f, Metric.ball y.val (r y) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric (compact_box hf)
    (fun _ => Metric.isOpen_ball) cover
  suffices ∀ g, Below f g → (∀ j, Small δ (g j)) → diff W v g = 0 from
    split sp laws loc hf hδ this Finset.univ f (fun _ => Set.Subset.rfl)
      (fun j hj => (hj (Finset.mem_univ _)).elim)
  intro g hg hs
  have hdis := restrict hf hg
  by_cases hz : ∃ i, g i = 0
  · obtain ⟨i,hi⟩ := hz
    have he : Function.update g i 0 = g := hi ▸ Function.update_eq_self i g
    have hu : Disjoined (word v (Function.update g i 0)) := by rwa [he]
    simpa only [he] using diff_zero laws loc i hu
  have hne (i) : ∃ z, z ∈ tsupport (g i) := by
    by_contra hn
    apply hz
    refine ⟨i,SchwartzMap.ext fun z => ?_⟩
    by_contra h'
    exact hn ⟨z,subset_tsupport _ h'⟩
  choose x hx using hne
  have hxf : x ∈ box f := Set.mem_univ_pi.mpr fun j => hg j (hx j)
  obtain ⟨y,hy⟩ := hd x hxf
  apply on_ball laws loc hdis (hr y) (h y) x (Set.mem_univ_pi.mpr hx)
  intro z hz
  exact hy (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j =>
    hs j _ (Set.mem_univ_pi.mp hz j) _ (hx j)))

end Assembly

theorem assembleNode : AssembleNode := by
  intro sp V _ _ W laws loc
  refine ⟨Assembly.smooth laws loc, fun w hw => ?_⟩
  let v := fun i => (w.get i).1
  let f := fun i => (w.get i).2
  have he : word v f = w := List.ofFn_get w
  have hf : Disjoined (word v f) := he.symm ▸ hw
  rw [← he, word, Point.value_fn]
  exact sub_eq_zero.mp (Assembly.all_words sp laws loc hf)

end
end TargetReconstruction.Words
