import Shell.Smear
import LatticeDag.XiTransfer

/-! # Words with separated supports

`Sep Q Z l`: the supports of `l` are compact, lie in the open set `Q`, and the difference of two points of different supports is not in the closed
set `Z`. For `Q` everything and `Z = {0}` this is `SepA`. For the cube and the periods it is `SepP d`. So the lemmas below serve the vacuum and the
torus at once. -/

noncomputable section

open scoped SchwartzMap Topology Pointwise
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4)
open LatticeGap.Xi (Word tests partialT SepA SepP Rules cube Apart)
open LatticeDag.Xi (periods)

namespace Shell

/-- The place where supports may lie: an open set and a closed symmetric set of forbidden differences. -/
structure Zone (Q Z : Set E4) : Prop where
  isOpen : IsOpen Q
  isClosed : IsClosed Z
  neg : ∀ x ∈ Z, -x ∈ Z
  /-- Zero is isolated in `Z`. -/
  gap : ∃ t > 0, ∀ x ∈ Z, ‖x‖ < t → x = 0

/-- No point of `A` and no point of `B` have a forbidden difference. -/
def Off (Z A B : Set E4) : Prop := ∀ x ∈ A, ∀ y ∈ B, x - y ∉ Z

def Sep (Q Z : Set E4) (l : List Test) : Prop :=
  (∀ f ∈ l, HasCompactSupport f ∧ tsupport f ⊆ Q) ∧ l.Pairwise fun f g : Test => Off Z (tsupport f) (tsupport g)

theorem Off.mono {Z A B A' B' : Set E4} (h : Off Z A B) (a : A' ⊆ A) (b : B' ⊆ B) : Off Z A' B' :=
  fun x hx y hy => h x (a hx) y (b hy)

theorem Zone.off_symm {Q Z : Set E4} (z : Zone Q Z) {A B : Set E4} (h : Off Z A B) : Off Z B A :=
  fun x hx y hy q => h y hy x hx (by simpa using z.neg _ q)

theorem sepA_eq : SepA = Sep Set.univ {0} := by
  funext l
  have e (f g : Test) : Disjoint (tsupport f) (tsupport g) ↔ Off {0} (tsupport f) (tsupport g) := by
    simp only [Off, Set.mem_singleton_iff, sub_eq_zero, Set.disjoint_left]
    exact ⟨fun h x hx y hy q => h hx (q ▸ hy), fun h x hx hy => h x hx x hy rfl⟩
  simp only [SepA, Sep, Set.subset_univ, and_true, e]

theorem sepA_iff {l : List Test} : SepA l ↔ Sep Set.univ {0} l := by rw [sepA_eq]

theorem sepP_eq (d : ℝ) : SepP d = Sep (cube d) (periods d) := by
  funext l
  simp only [SepP, Sep, Off, LatticeDag.Xi.apart_iff]

theorem sepP_iff {d : ℝ} {l : List Test} : SepP d l ↔ Sep (cube d) (periods d) l := by rw [sepP_eq]

theorem zoneA : Zone Set.univ {0} := ⟨isOpen_univ, isClosed_singleton, by simp, 1, one_pos, fun x hx _ => hx⟩

/-- A period different from zero has norm at least `d`. -/
theorem period_norm {d : ℝ} (hd : 0 < d) {x : E4} (h : x ∈ periods d) (n : x ≠ 0) : d ≤ ‖x‖ := by
  obtain ⟨k, rfl⟩ := h
  have : ∃ μ, k μ ≠ 0 := by
    by_contra q
    push_neg at q
    exact n (by ext μ; simp [q μ])
  obtain ⟨μ, hμ⟩ := this
  refine le_trans ?_ (PiLp.norm_apply_le _ μ)
  have h1 : (1 : ℝ) ≤ |(k μ : ℝ)| := by exact_mod_cast Int.one_le_abs hμ
  change d ≤ ‖d * (k μ : ℝ)‖
  rw [norm_mul, Real.norm_of_nonneg hd.le, Real.norm_eq_abs]
  exact le_mul_of_one_le_right hd.le h1

theorem zoneP {d : ℝ} (hd : 0 < d) : Zone (cube d) (periods d) :=
  ⟨LatticeDag.Xi.cube_open d, LatticeDag.Xi.periods_closed hd, by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    ext μ; simp, d, hd, fun x hx h => by
    by_contra n
    exact absurd (period_norm hd hx n) (not_le.2 h)⟩

variable {Q Z : Set E4}

theorem sep_cons {f : Test} {l : List Test} : Sep Q Z (f :: l) ↔
    (HasCompactSupport f ∧ tsupport f ⊆ Q ∧ ∀ g ∈ l, Off Z (tsupport f) (tsupport g)) ∧ Sep Q Z l := by
  unfold Sep
  rw [List.forall_mem_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, f, g⟩; exact ⟨⟨a, b, f⟩, c, g⟩
  · rintro ⟨⟨a, b, f⟩, c, g⟩; exact ⟨⟨⟨a, b⟩, c⟩, f, g⟩

/-- A list of tests with smaller supports. -/
theorem sep_shrink {l l' : List Test} (h : List.Forall₂ (fun f f' : Test => tsupport f' ⊆ tsupport f) l l') (s : Sep Q Z l) : Sep Q Z l' := by
  induction h with
  | nil => exact s
  | @cons f f' l l' a h ih =>
    obtain ⟨⟨c, q, o⟩, s'⟩ := sep_cons.1 s
    refine sep_cons.2 ⟨⟨c.isCompact.of_isClosed_subset (isClosed_tsupport _) a, a.trans q, fun g hg => ?_⟩, ih s'⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
    have hi' : i < l.length := by rw [h.length_eq]; exact hi
    exact (o _ (List.getElem_mem hi')).mono a (h.get hi' hi)

/-- The points that may be added to a separated list form an open set. -/
theorem Zone.open_off (z : Zone Q Z) {A : Set E4} (hA : IsCompact A) : IsOpen {x | ∀ y ∈ A, x - y ∉ Z} := by
  have e : {x | ∀ y ∈ A, x - y ∉ Z}ᶜ = A + Z := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not, Set.mem_add]
    constructor
    · rintro ⟨y, hy, h⟩; exact ⟨y, hy, _, h, by abel⟩
    · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨y, hy, by simpa using hw⟩
  rw [← isClosed_compl_iff, e]
  exact z.isClosed.add_left_of_isCompact hA

/-- **Room.** A compact set beside a separated list has a compact neighbourhood beside the list. -/
theorem Zone.room (z : Zone Q Z) {l : List Test} (hl : ∀ f ∈ l, HasCompactSupport f) {K : Set E4} (hK : IsCompact K) (hQ : K ⊆ Q)
    (h : ∀ f ∈ l, Off Z K (tsupport f)) : ∃ s > 0, IsCompact (cthickening s K) ∧ cthickening s K ⊆ Q ∧ ∀ f ∈ l, Off Z (cthickening s K) (tsupport f) := by
  classical
  let U : Set E4 := Q ∩ ⋂ f ∈ l.toFinset, {x | ∀ y ∈ tsupport (f : Test), x - y ∉ Z}
  have oU : IsOpen U := z.isOpen.inter (isOpen_biInter_finset fun f hf => z.open_off (hl f (List.mem_toFinset.1 hf)).isCompact)
  have kU : K ⊆ U := fun x hx => ⟨hQ hx, Set.mem_iInter₂.2 fun f hf y hy => h f (List.mem_toFinset.1 hf) x hx y hy⟩
  obtain ⟨s, s0, hs⟩ := hK.exists_cthickening_subset_open oU kU
  exact ⟨s, s0, hK.cthickening, fun x hx => (hs hx).1, fun f hf x hx y hy => Set.mem_iInter₂.1 (hs hx).2 f (List.mem_toFinset.2 hf) y hy⟩

theorem near_cthickening {s : ℝ} (S : Set E4) : Near s S (cthickening s S) := fun y hy x hx =>
  mem_cthickening_of_dist_le x y s S hy hx

section
variable {T : Theory} {ν : Word T.L → ℂ} (R : Rules T (Sep Q Z) ν)
include R

/-- The functional of the first test function. -/
theorem first_loc {l : Word T.L} (hl : Sep Q Z (tests l)) {K : Set E4} (hK : IsCompact K) (hQ : K ⊆ Q)
    (h : ∀ f ∈ tests l, Off Z K (tsupport f)) (V : T.L) : Loc K fun f => ν ((V, f) :: l) := by
  have ok (f : Test) (hf : tsupport f ⊆ K) : Sep Q Z (f :: tests l) :=
    sep_cons.2 ⟨⟨hK.of_isClosed_subset (isClosed_tsupport _) hf, hf.trans hQ, fun g hg => (h g hg).mono hf subset_rfl⟩, hl⟩
  refine ⟨fun c f f' hf hf' => R.test [] l V c f f' (ok f hf) (ok f' hf'), ?_⟩
  let W : Fin (l.length + 1) → T.L := Fin.cons V fun i => (l.get i).1
  let g (f : Test) : Fin (l.length + 1) → Test := Fin.cons f fun i => (l.get i).2
  let S : Fin (l.length + 1) → Set E4 := Fin.cons K fun i => tsupport (l.get i).2
  have eg (f : Test) : (List.ofFn fun j => (W j, g f j)) = (V, f) :: l := by
    rw [List.ofFn_succ]
    refine congrArg _ ?_
    change (List.ofFn fun i => ((l.get i).1, (l.get i).2)) = l
    exact List.ofFn_get l
  have mem (i : Fin l.length) : (l.get i).2 ∈ tests l := List.mem_map.2 ⟨_, List.get_mem l i, rfl⟩
  obtain ⟨C, s, hC⟩ := R.bound (l.length + 1) W S (fun j => by
      refine Fin.cases hK (fun i => ?_) j
      exact (hl.1 _ (mem i)).1.isCompact) fun f hf => by
    rw [List.ofFn_succ]
    have h0 : tsupport (f 0) ⊆ K := hf 0
    refine sep_shrink (l := f 0 :: tests l) (List.Forall₂.cons subset_rfl ?_) (ok _ h0)
    rw [List.forall₂_iff_get]
    refine ⟨by simp [tests], fun i h1 h2 => ?_⟩
    have := hf (Fin.succ ⟨i, by simpa [tests] using h1⟩)
    simpa [tests, S] using this
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) s
  let P : ℝ := ∏ i : Fin l.length, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (l.get i).2
  have P0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  refine ⟨|C| * P, m, by positivity, fun f hf => ?_⟩
  have b := hC (g f) fun j => by
    refine Fin.cases hf (fun i => ?_) j
    exact subset_rfl
  rw [eg, Fin.prod_univ_succ] at b
  refine b.trans ?_
  change C * (s.sup (schwartzSeminormFamily ℂ E4 ℂ) f * P) ≤ _
  calc _ ≤ |C| * (s.sup (schwartzSeminormFamily ℂ E4 ℂ) f * P) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (apply_nonneg _ _) P0)
    _ ≤ |C| * (sn m f * P) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm f) P0) (abs_nonneg C)
    _ = _ := by ring

theorem first_linear {l : Word T.L} {f : Test} (h : Sep Q Z (f :: tests l)) : IsLinearMap ℂ fun V : T.L => ν ((V, f) :: l) := by
  have z : ν ((0, f) :: l) = 0 := by simpa using R.label [] l 0 0 1 f h
  refine ⟨fun V W => by simpa using R.label [] l V W 1 f h, fun c V => ?_⟩
  have := R.label [] l V 0 c f h
  simpa [z] using this

theorem first_zero {l : Word T.L} {V : T.L} (h : Sep Q Z (tests l)) : ν ((V, 0) :: l) = 0 := by
  have s : Sep Q Z ((0 : Test) :: tests l) := by
    refine sep_cons.2 ⟨⟨?_, tsupport_zero_sub _, fun g _ x hx => (tsupport_zero_sub ∅ hx).elim⟩, h⟩
    exact isCompact_empty.of_isClosed_subset (isClosed_tsupport _) (tsupport_zero_sub ∅)
  have := R.test [] l V 1 0 0 s s
  simpa using this

theorem first_smul {l : Word T.L} {V : T.L} {f : Test} (c : ℂ) (h : Sep Q Z (f :: tests l)) : ν ((V, c • f) :: l) = c * ν ((V, f) :: l) := by
  have s : Sep Q Z ((0 : Test) :: tests l) := sep_shrink (List.Forall₂.cons (tsupport_zero_sub _) (List.forall₂_same.2 fun _ _ => subset_rfl)) h
  have := R.test [] l V c f 0 h s
  simpa [first_zero R (sep_cons.1 h).2] using this

end

end Shell
