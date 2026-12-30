import Recon.Proof.PointPairingHeat
import Recon.Proof.PointVectors
import Recon.Proof.HeatSymm
import Recon.Proof.NearContinue
import Recon.Proof.SwapPoints
import Recon.Proof.Rotations

/-! # The node `PointPairing`

Induction on the number `k` of points on the left. Both sides are antiholomorphic in these points, so it is enough to know them at Euclidean points
(`EuclidUnique`), and there it suffices to integrate the first point against test functions. `PointField.step` gives `e^{-σH} φ(h)` on the
left vector; it moves to the right vector, and there `step` with the hypothesis for `k` and `m + 1` applies. The common shift of all points by an
imaginary time (`Boundary`) makes the two arguments of the function equal. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.Pairing

open Wedge (bra Fwd nb_append)

/-! ## Lists of points -/

/-- The last point of the first list becomes the first point of the second list. -/
theorem app_move {α : Type*} {k m : ℕ} (a : α) (u : Fin k → α) (c : Fin m → α) (h : k + 1 + m = k + (m + 1)) (l : Fin (k + 1 + m)) :
    Fin.append (fun j : Fin (k + 1) => (Fin.cons a u : Fin (k + 1) → α) j.rev) c l =
      Fin.append (fun j : Fin k => u j.rev) (Fin.cons a c : Fin (m + 1) → α) (Fin.cast h l) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · rw [Fin.append_left]
    refine Fin.lastCases ?_ (fun l => ?_) l
    · have e : Fin.cast h (Fin.castAdd m (Fin.last k)) = Fin.natAdd k 0 := Fin.ext (by simp)
      rw [e, Fin.append_right, Fin.rev_last, Fin.cons_zero, Fin.cons_zero]
    · have e : Fin.cast h (Fin.castAdd m l.castSucc) = Fin.castAdd (m + 1) l := Fin.ext (by simp)
      rw [e, Fin.append_left, Fin.rev_castSucc, Fin.cons_succ]
  · have e : Fin.cast h (Fin.natAdd (k + 1) l) = Fin.natAdd k l.succ := Fin.ext (by simp; omega)
    rw [e, Fin.append_right, Fin.append_right, Fin.cons_succ]

theorem family_cast {L : Type*} (W : ∀ k : ℕ, (Fin k → L) → (Fin k → Fin 4 → ℂ) → ℂ) {n n' : ℕ} (h : n = n') {V : Fin n → L} {V' : Fin n' → L}
    {z : Fin n → Fin 4 → ℂ} {z' : Fin n' → Fin 4 → ℂ} (hV : ∀ l, V l = V' (Fin.cast h l)) (hz : ∀ l, z l = z' (Fin.cast h l)) :
    W n V z = W n' V' z' := by
  subst h
  rw [show V = V' from funext hV, show z = z' from funext hz]

theorem upAll_append {k m : ℕ} (σ : ℝ) (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) :
    upAll σ (Fin.append a b) = Fin.append (upAll σ a) (upAll σ b) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> funext μ <;> simp [upAll]

/-! ## The tube -/

/-- The two lists of points together are in the tube. -/
theorem pair_tube {k m : ℕ} {z : Fin k → Fin 4 → ℂ} {z' : Fin m → Fin 4 → ℂ} (hz : z ∈ tubeP k) (hz' : z' ∈ tubeP m) :
    Fin.append (bra z) z' ∈ tube (k + m) := by
  rw [mem_tubeP] at hz hz'
  rw [Wedge.mem_tube]
  intro a b ab
  rcases nb_append a b ab with ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, ha, hb⟩ | ⟨a, b, rfl, rfl, h⟩
  · simp only [Fin.append_left, bra]
    have := hz.1 b.rev a.rev (by simp [Fin.val_rev]; omega)
    simp only [Fwd, Complex.sub_im, Complex.conj_im] at this ⊢
    simpa [sub_eq_add_neg, add_comm] using this
  · simp only [Fin.append_left, Fin.append_right, bra]
    have p := hz.2 a.rev (by simp [Fin.val_rev]; omega)
    have q := hz'.2 b hb
    have := @LatticeGap.cone_convex ((z a.rev 0).im, fun s => (z a.rev s.succ).im) p ((z' b 0).im, fun s => (z' b s.succ).im) q
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_pow,
      ← Finset.mul_sum] at this
    simp only [Fwd, Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    simp only [add_comm (z' b _).im]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · simp only [Fin.append_right]
    exact hz'.1 a b h

theorem tubeP_convex (k : ℕ) : Convex ℝ (tubeP k) := by
  intro z hz z' hz' a b ha hb hab
  have := tube_convex hz hz' ha hb hab
  rw [tubeP, Set.mem_setOf_eq]
  convert this using 1
  funext j μ
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- Each point of the tube is a point of the tube moved to later times. -/
theorem exists_earlier {k : ℕ} {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) : ∃ ρ > 0, ∃ y ∈ tubeP k, z = upAll ρ y := by
  have c : Continuous fun ρ : ℝ => upAll (-ρ) z := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    unfold upAll
    split_ifs <;> fun_prop
  have z0 : upAll (-0) z = z := by funext j μ; simp [upAll]
  have e : ∀ᶠ ρ : ℝ in 𝓝 0, upAll (-ρ) z ∈ tubeP k := c.continuousAt.eventually_mem ((tubeP_open k).mem_nhds (by simpa only [z0] using hz))
  obtain ⟨ρ, h, h0⟩ := ((e.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  refine ⟨ρ, h0, _, h, ?_⟩
  rw [upAll_upAll, add_neg_cancel]
  funext j μ; simp [upAll]

/-- A Euclidean point is a point of `PointField.step`. -/
theorem euclid_step {k : ℕ} {y : Fin (k + 1) → E4} (hy : y ∈ later (k + 1)) :
    ∃ σ > 0, ∃ x : E4, ∃ z ∈ tubeP k, euclid y = Fin.cons (up σ x) (upAll σ z) := by
  refine ⟨y 0 0, hy.2 0, y 0 - y 0 0 • e0, euclid fun j => y j.succ - y 0 0 • e0, euclid_memP ⟨fun i j ij => ?_, fun j => ?_⟩, ?_⟩
  · simpa [e0] using hy.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr ij)
  · simpa [e0] using hy.1 0 j.succ (Fin.succ_pos j)
  · funext j μ
    refine Fin.cases ?_ (fun j => ?_) j
    · by_cases h : μ = 0
      · subst h; simp [euclid, up, e0]
      · simp [euclid, up, e0, h]
    · by_cases h : μ = 0
      · subst h; simp [euclid, upAll, e0]; ring
      · simp [euclid, upAll, e0, h]

theorem exists_later (k : ℕ) : ∃ x : Fin k → E4, x ∈ later k :=
  ⟨fun j => ((j.val : ℝ) + 1) • e0, fun i j ij => by simpa [e0] using ij, fun j => by simp [e0]; positivity⟩

/-- The common shift that makes the two arguments equal. -/
theorem points_move {k m : ℕ} (σ ρ : ℝ) (x : E4) (y : Fin k → Fin 4 → ℂ) (z' : Fin m → Fin 4 → ℂ) (h : k + 1 + m = k + (m + 1)) (l) :
    upAll (σ + ρ) (Fin.append (bra (Fin.cons (up σ x) (upAll σ (upAll ρ y)) : Fin (k + 1) → Fin 4 → ℂ)) z') l =
      Fin.append (bra y) (Fin.cons (up ρ x) (upAll ρ (upAll σ z')) : Fin (m + 1) → Fin 4 → ℂ) (Fin.cast h l) := by
  have e1 : upAll (σ + ρ) (bra (Fin.cons (up σ x) (upAll σ (upAll ρ y)) : Fin (k + 1) → Fin 4 → ℂ)) =
      fun j => (Fin.cons (up ρ x) (fun j μ => conj (y j μ)) : Fin (k + 1) → Fin 4 → ℂ) j.rev := by
    funext j μ
    simp only [bra, upAll]
    refine Fin.cases ?_ (fun j => ?_) j.rev
    · by_cases h : μ = 0 <;> simp [up, h]; ring
    · by_cases h : μ = 0 <;> simp [upAll, h]; ring
  rw [upAll_append, e1, show upAll (σ + ρ) z' = upAll ρ (upAll σ z') by rw [upAll_upAll, add_comm], app_move _ _ _ h]
  rfl

/-! ## The induction -/

variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}
  {W : ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ}

/-- The statement for `k` points on the left. -/
def Pairs (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth) (W : ∀ k : ℕ, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → ℂ) (k : ℕ) : Prop :=
  ∀ m (V : Fin k → T.L) (V' : Fin m → T.L), ∀ z ∈ tubeP k, ∀ z' ∈ tubeP m, ⟪(A k V z : T.H), (A m V' z' : T.H)⟫_ℂ =
    W (k + m) (Fin.append (fun j => T.star (V j.rev)) V') (Fin.append (bra z) z')

/-- One more point on the left, integrated against a test function. -/
theorem step_tests (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) (hW : ∀ k V, ∀ z ∈ tube k, ∀ σ : ℝ, W k V (upAll σ z) = W k V z) {k : ℕ}
    (ih : Pairs A W k) {m : ℕ} (V : Fin (k + 1) → T.L) (V' : Fin m → T.L) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k)
    {z' : Fin m → Fin 4 → ℂ} (hz' : z' ∈ tubeP m) {σ : ℝ} (hσ : 0 < σ) (h : Test) (ch : HasCompactSupport h) :
    ∫ x, h x * ⟪(A m V' z' : T.H), (A (k + 1) V (Fin.cons (up σ x) (upAll σ z)) : T.H)⟫_ℂ =
      ∫ x, h x * conj (W (k + 1 + m) (Fin.append (fun j => T.star (V j.rev)) V') (Fin.append (bra (Fin.cons (up σ x) (upAll σ z))) z')) := by
  obtain ⟨ρ, hρ, y, hy, rfl⟩ := exists_earlier hz
  have hs : upAll σ z' ∈ tubeP m := shift_mem hz' (t := (σ : ℂ) * I) (by simpa using hσ.le)
  let h' : Test := GoT.Deriv.cj h
  have eh (x) : h' x = conj (h x) := rfl
  have ch' : HasCompactSupport h' := ch.comp_left (g := conj) (map_zero _)
  let U' : Fin (m + 1) → T.L := Fin.cons (T.star (V 0)) V'
  have sy := (heat_laws T.U hT.spectrum κ hκ).2
  -- the function at the moved point
  have mv (x : E4) : W (k + 1 + m) (Fin.append (fun j => T.star (V j.rev)) V') (Fin.append (bra (Fin.cons (up σ x) (upAll σ (upAll ρ y)))) z') =
      ⟪(A k (fun j => V j.succ) y : T.H), (A (m + 1) U' (Fin.cons (up ρ x) (upAll ρ (upAll σ z'))) : T.H)⟫_ℂ := by
    rw [ih (m + 1) (fun j => V j.succ) U' y hy _ (step_mem hs x hρ), ← hW _ _ _ (pair_tube (step_mem hz x hσ) hz') (σ + ρ)]
    refine family_cast W (by omega) (fun l => ?_) (points_move σ ρ x y z' _)
    rw [← app_move (T.star (V 0)) (fun j => T.star (V j.succ)) V' (by omega) l]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j.rev <;> simp
  have r : ∫ x, h x * conj (W (k + 1 + m) (Fin.append (fun j => T.star (V j.rev)) V')
      (Fin.append (bra (Fin.cons (up σ x) (upAll σ (upAll ρ y)))) z')) =
      conj ⟪(A k (fun j => V j.succ) y : T.H), Band.smear T.U (κ ρ) (T.field (T.star (V 0)) h' (A m V' (upAll σ z')))⟫_ℂ := by
    have := hA.step m U' h' ch' ρ hρ _ hs (A k (fun j => V j.succ) y : T.H)
    simp only [U', Fin.cons_zero, Fin.cons_succ] at this
    rw [← this, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mv, eh, map_mul, Complex.conj_conj, U']
  rw [r, hA.step k V h ch σ hσ _ hz, ← sy ρ hρ, heat, heatPoints hT hκ hA _ hy hρ, inner_conj_symm, ← sy σ hσ, heat, heatPoints hT hκ hA _ hz' hσ]
  exact hT.laws.field_star (V 0) h h' eh _ _

theorem pairs_succ (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) (hd : ∀ k V, DifferentiableOn ℂ (W k V) (tube k))
    (hW : ∀ k V, ∀ z ∈ tube k, ∀ σ : ℝ, W k V (upAll σ z) = W k V z) {k : ℕ} (ih : Pairs A W k) : Pairs A W (k + 1) := by
  intro m V V' z hz z' hz'
  set X := Fin.append (fun j => T.star (V j.rev)) V' with hX
  let f : (Fin (k + 1) → Fin 4 → ℂ) → ℂ := fun z => ⟪(A m V' z' : T.H), (A (k + 1) V z : T.H)⟫_ℂ
  let g : (Fin (k + 1) → Fin 4 → ℂ) → ℂ := fun z => conj (W (k + 1 + m) X (Fin.append (bra z) z'))
  have df : DifferentiableOn ℂ f (tubeP (k + 1)) := hA.hol _ _ _
  have dg : DifferentiableOn ℂ g (tubeP (k + 1)) := by
    intro z hz
    have a : Differentiable ℂ fun w : Fin (k + 1) → Fin 4 → ℂ => (Fin.append (fun j => w j.rev) z' : Fin (k + 1 + m) → Fin 4 → ℂ) := by
      refine differentiable_pi.mpr fun l => Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [Fin.append_left]; fun_prop
      · simp only [Fin.append_right]; fun_prop
    have b : DifferentiableAt ℂ (fun w : Fin (k + 1) → Fin 4 → ℂ => W (k + 1 + m) X (Fin.append (fun j => w j.rev) z')) (star z) :=
      ((hd _ X).differentiableAt (tube_open.mem_nhds (pair_tube hz hz'))).comp (star z) a.differentiableAt
    exact (conj_conj b).differentiableWithinAt
  obtain ⟨x0, h0⟩ := exists_later (k + 1)
  have key : Set.EqOn f g (tubeP (k + 1)) := by
    refine euclidUnique (k + 1) _ (tubeP_open _) (tubeP_convex _) f g df dg x0 (euclid_memP h0) ?_
    filter_upwards [(later_open (k + 1)).mem_nhds h0] with y hy
    obtain ⟨σ, hσ, x, w, hw, e⟩ := euclid_step hy
    rw [e]
    have c := PointAux.continuous_step σ w
    exact congrFun (Near.eq_of_tests (df.continuousOn.comp_continuous c fun x => step_mem hw x hσ)
      (dg.continuousOn.comp_continuous c fun x => step_mem hw x hσ) fun h ch => step_tests hT hκ hA hW ih V V' hw hz' hσ h ch) x
  have := congrArg conj (key hz)
  simpa only [f, g, inner_conj_symm, Complex.conj_conj] using this

end Recon.Pairing

namespace Recon

open Pairing

/-- **The node `PointPairing`**, from `Boundary`. -/
theorem pointPairing_of (hB : Boundary) : PointPairing := by
  intro T hT κ hκ A hA W hC
  have hd (k V) : DifferentiableOn ℂ (W k V) (tube k) := (hC k V).1
  have hv (k V) : (∀ z ∈ tubeP k, W k V z = ⟪(T.Ω : T.H), (A k V z : T.H)⟫_ℂ) ∧ ∀ z ∈ tube k, ∀ σ : ℝ, W k V (upAll σ z) = W k V z := by
    obtain ⟨F, cF, h1, h2⟩ := hB T hT κ hκ A hA k V
    have e := continues_unique (hC k V) cF
    refine ⟨fun z hz => (e (mem_tubeP.mp hz).1).trans (h1 z hz), fun z hz σ => ?_⟩
    exact (e (shift_tube hz ((σ : ℂ) * I))).trans ((h2 z hz σ).trans (e hz).symm)
  have all (k : ℕ) : Pairs A W k := by
    induction k with
    | zero =>
      intro m V V' z hz z' hz'
      rw [hA.zero, ← (hv m V').1 z' hz']
      refine family_cast W (Nat.zero_add m).symm (fun l => ?_) fun l => ?_ <;>
      · have e : Fin.cast (Nat.zero_add m).symm l = Fin.natAdd 0 l := Fin.ext (by simp)
        rw [e, Fin.append_right]
    | succ k ih => exact pairs_succ hT hκ hA hd (fun k V => (hv k V).2) ih
  exact fun k m V V' z hz z' hz' => all k m V V' z hz z' hz'

theorem pointPairing : PointPairing := pointPairing_of boundary

example : PointPairing := pointPairing

end Recon
