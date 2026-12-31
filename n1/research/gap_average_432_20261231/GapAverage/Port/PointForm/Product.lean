import GapAverage.Port.PointForm.Continuous
import GapAverage.Port.PointForm.Limit
import GapAverage.Port.PointForm.Pair

/-! # The leaf `ProductsConverge`

SECTORS.md, Lemma 4 (a). Near two different points of one time the two fields commute up to a sign, so `pair_rapid` bounds the matrix elements of atoms by an
integrable function. The reproducing formula, used once for each field, gives the limit (`product_limit`). A label is a sum of an even and an odd one. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace ComplexConjugate

open MeasureTheory Filter Complex Metric GoT GoT.Theory LatticeGap SchwartzKernel

namespace PointForm

/-- Two different points of one time are spacelike, with a neighborhood. -/
theorem spacelike_near {x y : E4} (t : x 0 = y 0) (ne : x ≠ y) :
    ∃ r > 0, ∀ x' ∈ closedBall x r, ∀ y' ∈ closedBall y r, (x' 0 - y' 0) ^ 2 < spaceSq (x' - y') := by
  have c0 : Continuous fun p : E4 × E4 => (p.1 0 - p.2 0) ^ 2 := by fun_prop
  have c1 : Continuous fun p : E4 × E4 => spaceSq (p.1 - p.2) := by unfold spaceSq; fun_prop
  have pos : (x 0 - y 0) ^ 2 < spaceSq (x - y) := by
    rw [t, sub_self, sq, mul_zero]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) fun z => ne ?_
    have all := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp z.symm
    ext μ
    refine Fin.cases t (fun k => ?_) μ
    have := all k (Finset.mem_univ k)
    rw [sq_eq_zero_iff] at this
    exact sub_eq_zero.mp this
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp (isOpen_lt c0 c1) (x, y) pos
  refine ⟨r / 2, half_pos r0, fun x' hx y' hy => hr (?_ : dist (x', y') (x, y) < r)⟩
  rw [mem_closedBall] at hx hy
  rw [Prod.dist_eq]
  exact max_lt (by linarith) (by linarith)

variable {T : Theory}

/-- The fields commute up to one sign at spacelike distance. -/
def Graded (V W : T.L) : Prop :=
  ∃ ε : ℂ, ‖ε‖ ≤ 1 ∧ ∀ f g : Test, Spacelike f g → T.field V f * T.field W g = ε • (T.field W g * T.field V f)

theorem product_limit (h : Fields T) (sp : T.U.SpectrumIn forwardCone) {V W : T.L} (gr : Graded V W) (v w : T.U.smooth) {x y : E4} (t : x 0 = y 0) (ne : x ≠ y) :
    ∃ c, ∀ f g, ShrinksTo x f → ShrinksTo y g → Tendsto (fun j => ⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) : T.H)⟫_ℂ) atTop (𝓝 c) := by
  obtain ⟨r, r0, hr⟩ := spacelike_near t ne
  obtain ⟨g, hg, hgR, h1⟩ := exists_small_window (V := E4) (show 0 < r / 4 by positivity)
  have hρ : r / 4 < r / 2 := by linarith
  -- one order for the four fields
  obtain ⟨m1, o1⟩ := exists_ord h V
  obtain ⟨m2, o2⟩ := exists_ord h (T.star V)
  obtain ⟨m3, o3⟩ := exists_ord h W
  obtain ⟨m4, o4⟩ := exists_ord h (T.star W)
  let m := m1 + m2 + m3 + m4
  have o1 : Ord T m V := o1.mono (by omega)
  have o2 : Ord T m (T.star V) := o2.mono (by omega)
  have o3 : Ord T m W := o3.mono (by omega)
  have o4 : Ord T m (T.star W) := o4.mono (by omega)
  let S : Set Two := {z | z.1.1 ∈ closedBall x (r / 2) ∧ z.2.1 ∈ closedBall y (r / 2)}
  have sup {p : E4} {a : E4 × E4} (ha : a.1 ∈ closedBall p (r / 2)) : tsupport (atom g a) ⊆ closedBall p r :=
    (tsupport_atom hgR a).trans (closedBall_subset_closedBall' (by rw [mem_closedBall] at ha; linarith))
  have sw : Swap V W g g S := by
    obtain ⟨ε, ε1, hε⟩ := gr
    exact ⟨ε, ε1, fun z hz => hε _ _ fun a ha b hb => hr a (sup hz.1 ha) b (sup hz.2 hb)⟩
  obtain ⟨D, D0, hD⟩ := (pair_rapid h sp o1 o2 o3 o4 sw v w).region (K := 1 + (‖x‖ + ‖y‖ + r / 2)) (fun z hz => by
    have a := norm_le_norm_add_norm_sub' z.1.1 x
    have b := norm_le_norm_add_norm_sub' z.2.1 y
    have c := mem_closedBall_iff_norm.mp hz.1
    have d := mem_closedBall_iff_norm.mp hz.2
    constructor <;> linarith [norm_nonneg x, norm_nonneg y]) (dm E4)
  -- the two partial functionals
  let B : Test → Test → ℂ := fun f k => ⟪(w : T.H), (T.field V f (T.field W k v) : T.H)⟫_ℂ
  have c1 (f : Test) : ∃ L : Test →L[ℂ] ℂ, ∀ k, L k = B f k := by
    obtain ⟨C, C0, hC⟩ := o3 v
    refine ⟨clmOf (((innerSL ℂ (T.field (T.star V) (Deriv.cj f) w : T.H)).toLinearMap ∘ₗ T.U.smooth.subtype) ∘ₗ (LinearMap.applyₗ v) ∘ₗ T.field W)
      (‖(T.field (T.star V) (Deriv.cj f) w : T.H)‖ * C) m (by positivity) (fun k => ?_), fun k => ?_⟩
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
    · exact (h.field_star V f (Deriv.cj f) (fun _ => rfl) (T.field W k v) w).symm
  have c2 (k : Test) : ∃ L : Test →L[ℂ] ℂ, ∀ f, L f = B f k := by
    obtain ⟨C, C0, hC⟩ := o1 (T.field W k v)
    refine ⟨clmOf (((innerSL ℂ (w : T.H)).toLinearMap ∘ₗ T.U.smooth.subtype) ∘ₗ (LinearMap.applyₗ (T.field W k v)) ∘ₗ T.field V)
      (‖(w : T.H)‖ * C) m (by positivity) (fun f => ?_), fun f => rfl⟩
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC f) (norm_nonneg _)
  choose L1 hL1 using c1
  choose L2 hL2 using c2
  let l : E4 × E4 → ℂ := fun a => ∫ b, g (y - b.1) * wave (-b.2) y * L1 (atom g a) (atom g b)
  refine ⟨∫ a, g (x - a.1) * wave (-a.2) x * l a, fun f k hf hk => ?_⟩
  have bound (a : E4 × E4) (ha : a.1 ∈ closedBall x (r / 2)) (b : E4 × E4) (hb : b.1 ∈ closedBall y (r / 2)) :
      ‖L1 (atom g a) (atom g b)‖ ≤ D * (wt a ^ dm E4)⁻¹ * (wt b ^ dm E4)⁻¹ := by
    rw [hL1]; exact hD (a, b) ⟨ha, hb⟩
  have p0 (a : E4 × E4) : 0 ≤ D * (wt a ^ dm E4)⁻¹ := mul_nonneg D0 (inv_nonneg.mpr (pow_nonneg (wt_pos a).le _))
  have small : ∀ᶠ n : ℕ in atTop, r / 4 + 1 / ((n : ℝ) + 1) ≤ r / 2 := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).const_add (r / 4)
    rw [add_zero] at this
    exact (this.eventually_lt tendsto_const_nhds hρ).mono fun _ h => h.le
  have I0 : 0 ≤ ∫ a : E4 × E4, (wt a ^ dm E4)⁻¹ := integral_nonneg fun a => inv_nonneg.mpr (pow_nonneg (wt_pos a).le _)
  have key := limit_tendsto hg h1 hgR (D := sn 0 g * D * ∫ a : E4 × E4, (wt a ^ dm E4)⁻¹)
    (mul_nonneg (mul_nonneg (sn_nonneg _ _) D0) I0) hρ (p := x) (f := f) hf (fun n => L2 (k n)) l ?_ ?_
  · simpa only [hL2] using key
  · filter_upwards [small] with n hn a ha
    have := limit_bound hg h1 hgR (p0 a) (p := y) (f := k) hk hn (L1 (atom g a)) (bound a ha)
    rw [hL2, ← hL1]
    exact this.trans_eq (by ring)
  · intro a ha
    have := limit_tendsto hg h1 hgR (p0 a) hρ (p := y) (f := k) hk (fun _ => L1 (atom g a)) (fun b => L1 (atom g a) (atom g b))
      (Eventually.of_forall fun _ => bound a ha) (fun b _ => tendsto_const_nhds)
    exact this.congr fun n => by rw [hL1, hL2]

theorem spacelike_symm {f g : Test} (h : Spacelike f g) : Spacelike g f := fun x hx y hy => by
  have := h y hy x hx
  have e : spaceSq (x - y) = spaceSq (y - x) := Finset.sum_congr rfl fun k _ => by
    change (x k.succ - y k.succ) ^ 2 = (y k.succ - x k.succ) ^ 2; ring
  rw [e]; linarith [show (x 0 - y 0) ^ 2 = (y 0 - x 0) ^ 2 by ring]

/-- **The leaf.** -/
theorem productsConverge : LatticeDag.Sectors.ProductsConverge := fun T h hl sp V W v w => by
  let B : Test → Test → ℂ := fun f k => ⟪(w : T.H), (T.field V f (T.field W k v) : T.H)⟫_ℂ
  have par2 (X : T.L) : T.par (T.par X) = X := LinearMap.congr_fun (par_sq T) X
  let ev (X : T.L) : T.L := (1 / 2 : ℂ) • (X + T.par X)
  let od (X : T.L) : T.L := (1 / 2 : ℂ) • (X - T.par X)
  have hev (X : T.L) : T.par (ev X) = ev X := by simp only [ev, map_smul, map_add, par2]; rw [add_comm]
  have hod (X : T.L) : T.par (od X) = -od X := by simp only [od, map_smul, map_sub, par2]; rw [← smul_neg, neg_sub]
  have split (X : T.L) : X = ev X + od X := by simp only [ev, od]; module
  have g1 : Graded (ev V) W := ⟨1, by simp, fun f g s => by rw [one_smul]; exact hl.local_even _ _ (hev V) f g s⟩
  have g2 : Graded (od V) (ev W) := ⟨1, by simp, fun f g s => by rw [one_smul]; exact (hl.local_even _ _ (hev W) g f (spacelike_symm s)).symm⟩
  have g3 : Graded (od V) (od W) := ⟨-1, by simp, fun f g s => (hl.local_odd _ _ (hod V) (hod W) f g s).trans (neg_one_smul ℂ _).symm⟩
  have ex (p : E4 × E4) (hp : p ∈ {p : E4 × E4 | p.1 0 = p.2 0 ∧ p.1 ≠ p.2}) :
      ∃ c, ∀ f g, ShrinksTo p.1 f → ShrinksTo p.2 g → Tendsto (fun j => B (f j) (g j)) atTop (𝓝 c) := by
    obtain ⟨a, ha⟩ := product_limit h sp g1 v w hp.1 hp.2
    obtain ⟨b, hb⟩ := product_limit h sp g2 v w hp.1 hp.2
    obtain ⟨c, hc⟩ := product_limit h sp g3 v w hp.1 hp.2
    refine ⟨a + (b + c), fun f g hf hg => ((ha f g hf hg).add ((hb f g hf hg).add (hc f g hf hg))).congr fun j => ?_⟩
    have e : T.field V (f j) (T.field W (g j) v) = T.field (ev V) (f j) (T.field W (g j) v) +
        (T.field (od V) (f j) (T.field (ev W) (g j) v) + T.field (od V) (f j) (T.field (od W) (g j) v)) := by
      rw [← map_add, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← split W, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← split V]
    change _ = ⟪(w : T.H), (T.field V (f j) (T.field W (g j) v) : T.H)⟫_ℂ
    rw [e, Submodule.coe_add, Submodule.coe_add, inner_add_right, inner_add_right]
  classical
  let K : E4 × E4 → ℂ := fun p => if hp : p ∈ {p : E4 × E4 | p.1 0 = p.2 0 ∧ p.1 ≠ p.2} then (ex p hp).choose else 0
  have hK : ∀ p ∈ {p : E4 × E4 | p.1 0 = p.2 0 ∧ p.1 ≠ p.2}, ∀ f g, ShrinksTo p.1 f → ShrinksTo p.2 g →
      Tendsto (fun j => B (f j) (g j)) atTop (𝓝 (K p)) := fun p hp f g hf hg => by
    simp only [K, dif_pos hp]; exact (ex p hp).choose_spec f g hf hg
  exact ⟨K, continuousOn_of_shrinks hK, fun x y t ne f g hf hg => hK (x, y) ⟨t, ne⟩ f g hf hg⟩

end PointForm
