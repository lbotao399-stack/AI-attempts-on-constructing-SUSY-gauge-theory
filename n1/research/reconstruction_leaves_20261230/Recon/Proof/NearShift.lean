import Recon.Proof.NearContinue
import Recon.Proof.WordSpace

/-! # The node `NearShift`

`Quantized.matrix` is used for the words moved by `τ`, so that the field sits near time zero. The value of a word does not change if the whole word is
moved (`val_shift`). -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon
namespace Near

open WordSpaceForm

/-- The test function moved by `y`. -/
abbrev sh (y : E4) (g : Test) : Test := SchwartzMap.compSubConstCLM ℂ y g

theorem sh_apply (y : E4) (g : Test) (x : E4) : sh y g x = g (x - y) := rfl

/-- The word moved by `y`. -/
def shw (y : E4) (l : Wd) : Wd := l.map fun p => (p.1, sh y p.2)

theorem shw_moved (y : E4) (l : Wd) : Moved y l (shw y l) := by
  rw [Moved, shw, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by simp [sh_apply]⟩

theorem shw_back (y : E4) (l : Wd) : Moved y (shw (-y) l) l := by
  rw [Moved, shw, List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by simp [sh_apply]⟩

theorem sh_support {y : E4} {g : Test} {x : E4} (hx : x ∈ tsupport (sh y g)) : x - y ∈ tsupport g :=
  closure_minimal (s := Function.support (sh y g)) (t := (fun x => x - y) ⁻¹' tsupport g) (fun _ h => subset_tsupport _ h)
    ((isClosed_tsupport _).preimage (by fun_prop)) hx

theorem sh_compact {y : E4} {g : Test} (c : HasCompactSupport g) : HasCompactSupport (sh y g) :=
  c.comp_homeomorph (Homeomorph.subRight y)

theorem shw_ordered {y : E4} {l : Wd} (h : Ordered l) : Ordered (shw y l) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact sh_compact (h.1 q hq)
  · rw [shw, List.pairwise_map]
    refine h.2.imp fun {p q} e x hx z hz => ?_
    simpa using e _ (sh_support hx) _ (sh_support hz)

/-- The value of an ordered word does not change if the word is moved. -/
theorem val_shift {S : Schwinger} {G : Points} {o : Ops} (ax : Axioms S G o) (y : E4) {l : Wd} (hl : Ordered l) :
    val S (shw y l) = val S l := by
  have t := timeOrdered hl
  have t' : TimeOrdered fun j => sh y (l.get j).2 := ⟨fun j => sh_compact (t.1 j), fun i j ij x hx z hz => by
    simpa using t.2 i j ij _ (sh_support hx) _ (sh_support hz)⟩
  have e : val S (shw y l) = S l.length (fun j => (l.get j).1) fun j => sh y (l.get j).2 := by
    rw [val_length (shw y l) (List.length_map _).symm]
    simp [shw]
  rw [e, val, ax.points.kernel _ _ _ t, ax.points.kernel _ _ _ t']
  haveI : (volume : Measure (Fin l.length → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [← integral_add_right_eq_self _ (fun _ => y : Fin l.length → E4)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, sh_apply, add_sub_cancel_right]
  by_cases z : ∏ j, (l.get j).2 (x j) = 0
  · rw [z, mul_zero, mul_zero]
  · have s (j) : x j ∈ tsupport (l.get j).2 := subset_tsupport _ (Finset.prod_ne_zero_iff.mp z j (Finset.mem_univ j))
    have i : Function.Injective x := later_inj fun i j ij => t.2 i j ij _ (s i) _ (s j)
    congr 1
    exact ax.trans _ y x _ i

theorem flip_sub (x y : E4) : FieldNodes.flip (x - y) = FieldNodes.flip x - FieldNodes.flip y := by
  ext μ; simp [FieldNodes.flip]; ring

theorem flip_time (τ : ℝ) : FieldNodes.flip (τ • e0) = -(τ • e0) := by
  ext μ
  by_cases h : μ = 0
  · subst h; simp [FieldNodes.flip, e0]; ring
  · simp [FieldNodes.flip, e0, h]

/-- The reflected word moves in the other direction. -/
theorem refl_shift (o : Ops) (τ : ℝ) (l : Wd) : rw' o (shw (τ • e0) l) = shw (-(τ • e0)) (rw' o l) := by
  simp only [rw', shw, List.map_reverse, List.map_map]
  congr 2
  funext p
  refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
  simp only [Function.comp_apply, refl_apply, sh_apply]
  rw [flip_sub, ← flip_time, flip_flip]

theorem time_apply (τ : ℝ) : (τ • e0 : E4) 0 = τ := by simp [e0]

end Near

open Near WordSpaceForm

theorem nearShift : NearShift := by
  intro S G o ax K U Ω φ q k V F pF f pf τ t0 ht
  set y : E4 := τ • e0 with hy
  have y0 : y 0 = τ := time_apply τ
  set l := word (fun j => V j.succ) f with hl
  have lm (p) (hp : p ∈ l) : HasCompactSupport p.2 ∧ ∀ x ∈ tsupport p.2, τ < x 0 := by
    refine ⟨pf.1.1 p hp, ?_⟩
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact ht j
  have cf (j) : HasCompactSupport (f j) := pf.1.1 (V j.succ, f j) ((List.mem_ofFn' _ _).mpr ⟨j, rfl⟩)
  have pFt : Positive (shw y F) := ⟨shw_ordered pF.1, fun p hp x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have := pF.2 r hr _ (sh_support hx)
    rw [PiLp.sub_apply, y0] at this; linarith⟩
  have pL : Positive (shw (-y) l) := ⟨shw_ordered pf.1, fun p hp x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have := (lm r hr).2 _ (sh_support hx)
    rw [PiLp.sub_apply, PiLp.neg_apply, y0] at this; linarith⟩
  obtain ⟨δ, d0, w, cw, dw, wr, wi⟩ := q.matrix (shw y F) _ (shw (-y) l) (V 0) pFt pL (reflected o _)
  obtain ⟨m, m0, hm⟩ := gap cf ht
  have dd : min δ (min τ m) ≤ δ := min_le_left _ _
  refine ⟨shw y F, shw (-y) l, shw_moved y F, pL, shw_back y l, min δ (min τ m), lt_min d0 (lt_min t0 m0), w,
    cw.mono fun p hp => lt_of_lt_of_le hp dd, fun a => (dw a).mono fun z hz => lt_of_lt_of_le hz dd, wr, fun h ch sh' => ?_⟩
  have we : word V (Fin.cons h f) = (V 0, h) :: l := by simp [word, hl, List.ofFn_succ]
  have hs (x) (hx : x ∈ tsupport h) : 0 < x 0 ∧ x 0 < τ + m := by
    have a := abs_lt.mp ((sh' x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have b := abs_lt.mp ((sh' x hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨by linarith, by linarith⟩
  have pw : Positive (word V (Fin.cons h f)) := by
    rw [we]
    refine ⟨⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun p hp x hx z hz => ?_, pf.1.2⟩⟩, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ch
      · exact (lm p hp).1
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact (hs x hx).2.trans (hm j z hz)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact fun x hx => (hs x hx).1
      · exact pf.2 p hp
  refine ⟨pw, ?_⟩
  have e : rw' o (shw y F) ++ (V 0, sh (-y) h) :: shw (-y) l = shw (-y) (rw' o F ++ word V (Fin.cons h f)) := by
    rw [refl_shift, we]; simp [shw, hy]
  rw [K.inner_cls F _ _ pF pw (reflected o F), ← val_shift ax (-y) (ordered_append o pF pw), ← e,
    wi (sh (-y) h) (sh_compact ch) fun x hx => by
      have := sh' _ (sh_support hx)
      rw [PiLp.sub_apply, PiLp.neg_apply, y0] at this
      exact lt_of_lt_of_le (by simpa using this) dd,
    ← integral_sub_right_eq_self _ y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have xs : (fun j : Fin 3 => (x - y) j.succ) = fun j => x j.succ := by
    funext j; simp [hy, e0, Fin.succ_ne_zero]
  have x0 : (x - y) 0 = x 0 - τ := by rw [PiLp.sub_apply, y0]
  simp only [xs, x0]
  rw [sh_apply, sub_neg_eq_add, sub_add_cancel]

example : NearShift := nearShift

end Recon
