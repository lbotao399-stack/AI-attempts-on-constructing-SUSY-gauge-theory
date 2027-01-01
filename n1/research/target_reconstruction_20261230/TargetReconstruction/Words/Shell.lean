import TargetReconstruction.Words.Nodes
import TargetReconstruction.Periodic.ChainPlanes

/-!
# One derivative costs one shell
Choose a translation that puts the larger balls inside cells. A positive gap keeps
the prefix of shell fields separate from all tests in the smaller balls. Apply
the momentum identity first with the outermost cutoff. The gap shrinks at each
step, but the fixed set of labels gives the same seminorm order at every depth.
-/

namespace TargetReconstruction.Words
open Complex Filter Paper TargetReconstruction TargetReconstruction.Periodic Metric
open scoped Topology ContDiff SchwartzMap LineDeriv
noncomputable section
namespace Shell

variable {V : Type} {k : ℕ} {y : Fin k → Space} {v : Fin k → V}
  {ℓ ρ ε : ℝ} {A : Finset V} {p w : Word V}

/-- The outer balls fit in translated cells and the centers are well separated. -/
structure Room (ℓ ρ : ℝ) (y : Fin k → Space) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  far : ∀ i j, i ≠ j → 4 * ρ < dist (y i) (y j)
  place : ∃ a : Space, ∀ i, ∀ δ : ℝ, δ ≤ ρ →
    ∃ n, ∀ x : Space, x - a ∈ closedBall (y i) (2*ρ) → x ∈ Cell ℓ δ n

theorem room (hℓ : 0 < ℓ) (hy : Function.Injective y) : ∃ ρ, Room ℓ ρ y := by
  let d := ℓ / ((k : ℝ) + 1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨b, _, hb⟩ := Chain.planes4 0 (q := k) hd
    (le_of_eq (mul_div_cancel₀ ℓ (by positivity))) (List.ofFn y) (by simp)
  have hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 4*r < dist (y i) (y j) := by
    simp only [eventually_all]
    intro i j hij
    have ht := dist_pos.mpr (hy.ne hij)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < dist (y i) (y j) / 4 by positivity)]
      with r hr
    linarith [hr.2]
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ r < d/6 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < (1:ℝ) by norm_num),
      Ioo_mem_nhdsGT (show 0 < d/6 by positivity)] with r hr hd'
    exact ⟨hr.1,hr.2,hd'.2⟩
  obtain ⟨ρ, hf', hρ, h1, hd'⟩ := (hf.and small).exists
  refine ⟨ρ, hρ, h1.le, hf', -b, fun i δ hδ => ?_⟩
  apply Chain.in_cell hℓ (ρ := 2*ρ) (c := y i - b)
    (X := {x : Space | x - -b ∈ closedBall (y i) (2*ρ)})
  · intro x hx μ
    change x - -b ∈ closedBall (y i) (2*ρ) at hx
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_sub_right_comm] at hx
    rw [show x - y i + b = x - (y i - b) by abel] at hx
    simpa using (PiLp.norm_apply_le (x - (y i - b)) μ).trans hx
  · intro μ n
    rw [PiLp.sub_apply]
    exact le_trans (by linarith : 2*ρ + δ ≤ d/2)
      (hb _ (List.mem_ofFn.mpr ⟨i,rfl⟩) μ n)

/-- All labels belong to one finite set. Every field fits in a larger ball. -/
structure Fits (y : Fin k → Space) (ρ ε : ℝ) (A : Finset V) (w : Word V) : Prop where
  fields : ∀ e ∈ w, e.1 ∈ A ∧ ∃ j, tsupport e.2 ⊆ closedBall (y j) (2*ρ)
  sep : w.Pairwise fun e f => ∀ x ∈ tsupport e.2, ∀ z ∈ tsupport f.2, ε ≤ dist x z

theorem Fits.disjoined (h : Fits y ρ ε A w) (he : 0 < ε) : Disjoined w := by
  refine ⟨fun e hmem => ?_, h.sep.imp fun hsep => Set.disjoint_left.mpr fun x hx hz => ?_⟩
  · obtain ⟨i, hi⟩ := (h.fields e hmem).2
    exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hi
  · exact he.not_ge (by simpa using hsep x hx x hz)

/-- A prefix leaves a gap of width ε around every smaller ball. -/
structure Outer (y : Fin k → Space) (ρ ε : ℝ) (A : Finset V) (p : Word V) : Prop
    extends Fits y ρ ε A p where
  pos : 0 < ε
  small : ε ≤ ρ
  gap : ∀ e ∈ p, ∀ x ∈ tsupport e.2, ∀ j, ρ + ε ≤ dist x (y j)

theorem Outer.empty (h : 0 < ρ) : Outer y ρ ρ A [] :=
  ⟨⟨by simp, .nil⟩, h, le_rfl, by simp⟩

theorem Outer.append (h : Outer y ρ ε A p) (hr : Room ℓ ρ y)
    (hv : ∀ j, v j ∈ A) {g} (hg : Near y ρ g) : Fits y ρ ε A (p ++ word v g) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with he|he
    · exact h.fields e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    exact ⟨hv j,j,(hg j).trans (closedBall_subset_closedBall (by linarith [hr.pos]))⟩
  · refine List.pairwise_append.mpr ⟨h.sep,List.pairwise_ofFn.mpr ?_,?_⟩
    · intro i j hij x hx z hz
      have h1 := mem_closedBall.mp (hg i hx)
      rw [dist_comm] at h1
      linarith [h.small, hr.pos, hr.far i j hij.ne, mem_closedBall.mp (hg j hz),
        dist_triangle4 (y i) x z (y j)]
    · intro e he f hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      intro x hx z hz
      linarith [h.gap e he x hx j, mem_closedBall.mp (hg j hz), dist_triangle x z (y j)]

section
variable [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ} {C : Constants V}

/-- Translate only when applying the bound. The derivative order depends just on A. -/
theorem estimate (hℓ : 0 < ℓ) (law : SmearedLaws W)
    (bound : ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    (hr : Room ℓ ρ y) (he : 0 < ε) (hs : ε ≤ ρ) (hw : Fits y ρ ε A w) :
    ‖W w‖ ≤ (w.map fun e => Chain.factor C ⟨A,ε⟩ * size (C.r A) e.2).prod := by
  obtain ⟨a, ha⟩ := hr.place
  let c := fun e : V × Test => Chain.cellOf ℓ (tsupport e.2)
  let κ := fun _ : Fin 4 → ℤ => (⟨A,ε⟩ : Kind V)
  have hc : InCells ℓ κ c (w.map (Chain.move a)) := by
    constructor
    · intro e he'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he'
      exact (hw.fields f hf).1
    · exact fun _ _ => ⟨he,hs.trans hr.small⟩
    · intro e he'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he'
      obtain ⟨j,hj⟩ := (hw.fields f hf).2
      obtain ⟨n, hn⟩ := ha j ε hs
      exact Chain.sub_cellOf hℓ he ⟨n, fun x hx => hn x (hj (Chain.shift_supp hx))⟩
    · rw [List.pairwise_map]
      refine hw.sep.imp fun h _ x hx z hz => ?_
      simpa [dist_eq_norm] using h _ (Chain.shift_supp hx) _ (Chain.shift_supp hz)
  have ht : List.Forall₂ (ShiftOf a) w (w.map (Chain.move a)) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
      fun e _ => ⟨rfl,fun x => by simp [Chain.move, shift_apply]⟩)
  rw [← law.translation a _ _ (hw.disjoined he) ht]
  refine (bound κ c _ hc).trans ?_
  unfold Constants.factors
  rw [List.map_map]
  have hp : 0 ≤ Chain.factor C ⟨A,ε⟩ := (Chain.factor_pos C he).le
  exact List.prod_map_le_prod_map₀ _ _ (fun _ _ => mul_nonneg hp (Chain.size_nonneg _ _))
    fun e _ => mul_le_mul_of_nonneg_left (Chain.size_shift a e.2 _) hp

theorem base (hℓ : 0 < ℓ) (law : SmearedLaws W)
    (bound : ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    (hr : Room ℓ ρ y) (hv : ∀ j, v j ∈ A) (h : Outer y ρ ε A p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g, Near y ρ g →
      ‖W (p ++ word v g)‖ ≤ B * ∏ j, size (C.r A) (g j) := by
  let D := Chain.factor C ⟨A,ε⟩
  let F := fun e : V × Test => D * size (C.r A) e.2
  have hd : 0 ≤ D := (Chain.factor_pos C h.pos).le
  refine ⟨(p.map F).prod * D ^ k,
    mul_nonneg (Chain.prod_nonneg' fun _ _ => mul_nonneg hd (Chain.size_nonneg _ _))
      (pow_nonneg hd _), fun g hg => ?_⟩
  refine (estimate hℓ law bound hr h.pos h.small (h.append hr hv hg)).trans_eq ?_
  change ((p ++ word v g).map F).prod = _
  rw [List.map_append, List.prod_append, word, List.map_ofFn, List.prod_ofFn]
  simp [F, Finset.prod_mul_distrib, mul_assoc]

end

/-- The derivative stays in the old support, even after iteration. -/
theorem iter_supp (σ : Fin 4) (m : ℕ) (f : Test) :
    tsupport ((der σ)^[m] f) ⊆ tsupport f := by
  induction m with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans ih

structure Cutoff (a : Space) (ρ ε : ℝ) (χ : Test) : Prop where
  compact : HasCompactSupport χ
  one : ∀ x ∈ closedBall a ρ, ∀ᶠ z in 𝓝 x, χ z = 1
  supp : tsupport χ ⊆ closedBall a (ρ + ε/2)
  inner : ∀ μ, ∀ x ∈ tsupport (der μ χ), ρ + ε/4 ≤ dist x a

theorem cutoff (a : Space) (hρ : 0 < ρ) (he : 0 < ε) : ∃ χ, Cutoff a ρ ε χ := by
  let b : ContDiffBump a := ⟨ρ + ε/4, ρ + ε/2, by positivity, by linarith⟩
  have hc := b.hasCompactSupport.comp_left (g := Complex.ofReal) ofReal_zero
  let χ : Test := hc.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff)
  have one (x : Space) (hx : dist x a < ρ + ε/4) :
      ⇑χ =ᶠ[𝓝 x] Function.const Space (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball a b.rIn from hx)] with z hz
    change (b z : ℂ) = 1
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one]
  refine ⟨χ, hc, fun x hx => one x (by linarith [mem_closedBall.mp hx]), ?_, ?_⟩
  · exact (tsupport_comp_subset (g := Complex.ofReal) ofReal_zero b).trans
      (le_of_eq b.tsupport_eq)
  · intro μ
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_id.dist continuous_const))
    intro x hx
    change ρ + ε/4 ≤ dist x a
    by_contra! hlt
    apply hx
    rw [der, SchwartzMap.lineDerivOp_apply_eq_fderiv, (one x hlt).fderiv_eq, fderiv_const]
    rfl

/-- Split at one slot, keeping the two other lists independent of its test. -/
theorem slot (v : Fin k → V) (g : Fin k → Test) (i : Fin k) :
    ∃ u t : Word V, (∀ f, word v (Function.update g i f) = u ++ (v i,f) :: t) ∧
      ∀ e ∈ u ++ t, ∃ j, j ≠ i ∧ e = (v j,g j) := by
  obtain ⟨l,r,he⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange k
  rw [he,List.nodup_append] at hn
  have hl : ∀ j ∈ l, j ≠ i := fun j hj => hn.2.2 j hj i List.mem_cons_self
  have hr : ∀ j ∈ r, j ≠ i := fun j hj h => hn.2.1.notMem (h ▸ hj)
  let F := fun j => (v j,g j)
  refine ⟨l.map F,r.map F,fun f => ?_,fun e h => ?_⟩
  · have aux (s : List (Fin k)) (hs : ∀ j ∈ s, j ≠ i) :
        s.map (fun j => (v j,Function.update g i f j)) = s.map F := by
      apply List.map_congr_left
      intro j hj
      simp [F, Function.update_of_ne (hs j hj)]
    rw [word,List.ofFn_eq_map,he,List.map_append,List.map_cons,aux l hl,aux r hr,
      Function.update_self]
  · rw [← List.map_append] at h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨j,(List.mem_append.mp hj).elim (hl j) (hr j),rfl⟩

theorem Outer.add (h : Outer y ρ ε A p) (hr : Room ℓ ρ y) (i : Fin k)
    {χ : Test} (hc : Cutoff (y i) ρ ε χ) {b : V} (hb : b ∈ A) (μ : Fin 4) :
    Outer y ρ (ε/4) A ((b,der μ χ) :: p) := by
  have ht : tsupport (der μ χ) ⊆ closedBall (y i) (ρ + ε/2) :=
    (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans hc.supp
  have he := h.pos
  have hs := h.small
  refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,?_⟩⟩, by positivity, by linarith, ?_⟩
  · intro e he'
    rcases List.mem_cons.mp he' with rfl|he'
    · exact ⟨hb,i,ht.trans (closedBall_subset_closedBall (by linarith))⟩
    exact h.fields e he'
  · intro e he' x hx z hz
    have tri := dist_triangle z x (y i)
    rw [dist_comm z x] at tri
    linarith [h.gap e he' z hz i, mem_closedBall.mp (ht hx)]
  · exact h.sep.imp fun hsep x hx z hz => by linarith [hsep x hx z hz]
  · intro e he' x hx j
    rcases List.mem_cons.mp he' with rfl|he'
    · by_cases hij : i = j
      · subst j
        exact hc.inner μ x hx
      have tri := dist_triangle (y i) x (y j)
      rw [dist_comm (y i) x] at tri
      linarith [hr.far i j hij, mem_closedBall.mp (ht hx)]
    linarith [h.gap e he' x hx j]

variable {W : Word V → ℂ} {Θ : Fin 4 → Fin 4 → V}

/-- The identity in Momentum, with the family of labels fixed. -/
def Flux (W : Word V → ℂ) (Θ : Fin 4 → Fin 4 → V) : Prop :=
  ∀ (u t : Word V) (b : V) (f χ : Test) (σ : Fin 4),
    Disjoined (u ++ (b,f) :: t) → HasCompactSupport χ →
    (∀ x ∈ tsupport f, ∀ᶠ z in 𝓝 x, χ z = 1) →
    (∀ e ∈ u ++ t, Disjoint (tsupport χ) (tsupport e.2)) →
    ∑ μ, W ((Θ μ σ, der μ χ) :: (u ++ (b,f) :: t)) = W (u ++ (b,der σ f) :: t)

theorem expand (flux : Flux W Θ) (hr : Room ℓ ρ y) (hv : ∀ j, v j ∈ A)
    (h : Outer y ρ ε A p) (i : Fin k) (σ : Fin 4) {χ} (hc : Cutoff (y i) ρ ε χ)
    {g} (hg : Near y ρ g) {f : Test} (hf : tsupport f ⊆ closedBall (y i) ρ) :
    W (p ++ word v (Function.update g i (der σ f))) =
      ∑ μ, W (((Θ μ σ,der μ χ) :: p) ++ word v (Function.update g i f)) := by
  obtain ⟨u,t,hs,ho⟩ := slot v g i
  have hg' : Near y ρ (Function.update g i f) := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hf
    rw [Function.update_of_ne hj]
    exact hg j
  have hd := (h.append hr hv hg').disjoined h.pos
  rw [hs,← List.append_assoc] at hd
  simp only [hs, List.cons_append, ← List.append_assoc]
  symm
  refine flux _ _ _ _ _ _ hd hc.compact (fun x hx => hc.one x (hf hx)) ?_
  intro e he
  rw [List.append_assoc] at he
  rcases List.mem_append.mp he with he | he
  · apply Set.disjoint_left.mpr
    intro x hx hz
    linarith [h.pos, h.gap e he x hz i, mem_closedBall.mp (hc.supp hx)]
  obtain ⟨j,hj,rfl⟩ := ho e he
  exact Disjoint.mono hc.supp (hg j) (closedBall_disjoint_closedBall
    (by linarith [h.small, hr.pos, hr.far i j hj.symm]))

variable [AddCommGroup V] [Module ℂ V] {C : Constants V}

/-- Keep the earlier shell fields fixed while removing the remaining derivatives. -/
theorem iterate (hℓ : 0 < ℓ) (law : SmearedLaws W)
    (bound : ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    (flux : Flux W Θ) (hr : Room ℓ ρ y) (hv : ∀ j, v j ∈ A)
    (hΘ : ∀ μ σ, Θ μ σ ∈ A) (i : Fin k) (σ : Fin 4) (m : ℕ)
    (h : Outer y ρ ε A p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g, Near y ρ g →
      ‖W (p ++ word v (Function.update g i ((der σ)^[m] (g i))))‖ ≤
        B * ∏ j, size (C.r A) (g j) := by
  induction m generalizing ε p with
  | zero =>
    simpa using base hℓ law bound hr hv h
  | succ m ih =>
    obtain ⟨χ,hχ⟩ := cutoff (y i) hr.pos h.pos
    choose B hB hle using fun μ => ih (h.add hr i hχ (hΘ μ σ) μ)
    refine ⟨∑ μ, B μ, Finset.sum_nonneg fun μ _ => hB μ, fun g hg => ?_⟩
    rw [Function.iterate_succ_apply', expand flux hr hv h i σ hχ hg
      ((iter_supp σ m (g i)).trans (hg i)), Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => hle μ g hg)

end Shell
open Shell

theorem shellNode : ShellNode := by
  classical
  intro V _ _ W ℓ hℓ law cells mom k y v hy
  obtain ⟨C,bound⟩ := cells
  obtain ⟨Θ,flux⟩ := mom
  obtain ⟨ρ,hr⟩ := room hℓ hy
  let A := Finset.univ.image v ∪ Finset.univ.image (fun q : Fin 4 × Fin 4 => Θ q.1 q.2)
  have hv (j) : v j ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
  have hΘ (μ σ) : Θ μ σ ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(μ,σ),Finset.mem_univ _,rfl⟩)
  refine ⟨ρ,hr.pos,C.r A,fun i j hij => closedBall_disjoint_closedBall
    (by linarith [hr.pos,hr.far i j hij]),fun m => ?_⟩
  have empty : Outer y ρ ρ A [] := Outer.empty hr.pos
  obtain ⟨B,hB,h0⟩ := base hℓ law bound hr hv empty
  choose D hD hd using fun i σ => Shell.iterate hℓ law bound (Θ := Θ) flux hr hv hΘ i σ m empty
  have hs (i) : 0 ≤ ∑ σ, D i σ := Finset.sum_nonneg fun σ _ => hD i σ
  have ht : 0 ≤ ∑ i, ∑ σ, D i σ := Finset.sum_nonneg fun i _ => hs i
  refine ⟨B + ∑ i, ∑ σ, D i σ,add_nonneg hB ht,fun g hg => ?_⟩
  have hp := Finset.prod_nonneg (s := Finset.univ) fun j _ => Chain.size_nonneg (C.r A) (g j)
  constructor
  · exact (h0 g hg).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) hp)
  · intro i σ
    refine (hd i σ g hg).trans (mul_le_mul_of_nonneg_right ?_ hp)
    exact le_trans (Finset.single_le_sum (fun τ _ => hD i τ) (Finset.mem_univ σ))
      ((Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hB))

end
end TargetReconstruction.Words
