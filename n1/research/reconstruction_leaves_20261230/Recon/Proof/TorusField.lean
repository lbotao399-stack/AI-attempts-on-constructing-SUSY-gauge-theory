import Recon.Proof.TorusPeriod
import LatticeDag.OneMap
import LatticeMove.Correlation

/-!
# Node 9 of `TorusTranslation`: one smeared field of P

The sites of the cover run over the cube `(-d, d)⁴`. A site of the support and its image both lie strictly inside, so no site passes the end of the
cover. The shift is by `d` sites and `q` periods (`PolyMove`, `PolyPeriod`). The number that is subtracted is a mean value in A. It is the same for
both test functions, since both supports lie in the box of A.
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi GoT LatticeMove
open XuGap.ActualFiniteSU2OverlapU01

theorem cls_add {m : ℕ} [NeZero m] (a b : ℤ) : cls m (a + b) = cls m a + cls m b := by
  have h (c : ℤ) : ((cls m c).val : ℤ) = c % m := Int.toNat_of_nonneg (Int.emod_nonneg c (Int.natCast_ne_zero.2 (NeZero.ne m)))
  apply Fin.ext
  apply Int.ofNat_inj.1
  rw [Fin.val_add, Int.natCast_mod, Nat.cast_add, h, h, h, ← Int.add_emod]

theorem shift_add {m : ℕ} [NeZero m] (d e : Fin 4 → ℤ) (y : Site m) : shiftSite (fun μ => d μ + e μ) y = shiftSite e (shiftSite d y) :=
  site_ext fun μ => by rw [coord_shift, coord_shift, coord_shift, cls_add, add_assoc]

/-- Two numbers in `[0, n)` that differ by a multiple of `n` are equal. -/
theorem no_wrap {n a b w : ℤ} (ha : 0 ≤ a) (ha' : a < n) (hb : 0 ≤ b) (hb' : b < n) (h : b = a - n * w) : w = 0 := by
  by_contra q
  rcases lt_or_gt_of_ne q with q | q <;> nlinarith

variable {P : Programme} (X : Auxiliary P)

theorem side_eq (N : ℕ) : (X.size N : ℝ) * P.tr.a N = X.d := X.lattice_side N

/-- The total shift in lattice units. Lattice axis `μ` is coordinate `μ + 1`. -/
def total (N : ℕ) (d q : Fin 4 → ℤ) : Fin 4 → ℤ := fun μ => d (μ + 1) + X.size N * q (μ + 1)

theorem vec_eq (N : ℕ) (d q : Fin 4 → ℤ) (μ : Fin 4) :
    (meshVec (P.tr.a N) d + meshVec X.d q) μ = P.tr.a N * (total X N d q (μ - 1) : ℝ) := by
  change P.tr.a N * (d μ : ℝ) + X.d * (q μ : ℝ) = _
  rw [total, sub_add_cancel, ← side_eq X N]; push_cast; ring

theorem pos_eq (N : ℕ) (y : Site (2 * X.size N)) (μ : Fin 4) : X.pos N y μ = P.tr.a N * ((coord y (μ - 1)).val - (X.size N : ℝ)) := rfl

/-- In the cube a coordinate of the cover is between 0 and the number of sites. -/
theorem coord_cube {N : ℕ} {c : ℤ} (h : |P.tr.a N * ((c : ℝ) - X.size N)| < X.d) : 0 ≤ c ∧ c < ((2 * X.size N : ℕ) : ℤ) := by
  have ha := P.tr.a_pos N
  rw [← side_eq X N, abs_lt] at h
  have h1 : (0 : ℝ) < c := by
    by_contra p
    push_neg at p
    nlinarith [h.1, mul_nonneg ha.le (neg_nonneg.2 p)]
  have h2 : (c : ℝ) < 2 * X.size N := by
    by_contra p
    push_neg at p
    nlinarith [h.2, mul_nonneg ha.le (sub_nonneg.2 p)]
  constructor
  · exact_mod_cast h1.le
  · push_cast; exact_mod_cast h2

/-- The polynomials of the renormalized fields are gauge invariant. -/
theorem ren_turn {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) (u : SU2) :
    turn u (R.ren i N V γ) = R.ren i N V γ := by
  obtain ⟨k, hk⟩ := OneMap.exists_dim V
  exact (R.ren_dim i N k V hk γ).2 u

theorem poly_total (N : ℕ) (d q : Fin 4 → ℤ) (a : ℝ) (U : Config (X.size N)) (y : Site (2 * X.size N)) (Q : Raw) (hQ : ∀ u, turn u Q = Q) :
    Magnetic.polyAt a U (shiftSite (total X N d q) y) Q =
      csub (fun μ => d (μ + 1)) (Magnetic.polyAt a (cmove (fun μ => d (μ + 1)) U) y Q) := by
  have e : shiftSite (total X N d q) y = shiftSite (fun μ => (X.size N : ℤ) * q (μ + 1)) (shiftSite (fun μ => d (μ + 1)) y) :=
    shift_add (fun μ => d (μ + 1)) (fun μ => (X.size N : ℤ) * q (μ + 1)) y
  rw [e, polyPeriod _ (fun μ => q (μ + 1)) a U _ Q hQ, polyMove]

/-- A site and its image, when one of them lies in a support. -/
theorem site_cases {f : Test} {d q : Fin 4 → ℤ} (N : ℕ) (hf : tsupport (f : E4 → ℂ) ⊆ cube X.d)
    (hg : tsupport (BoundsSplit.shiftT (meshVec (P.tr.a N) d + meshVec X.d q) f : E4 → ℂ) ⊆ cube X.d) (y : Site (2 * X.size N)) :
    X.pos N (shiftSite (total X N d q) y) - (meshVec (P.tr.a N) d + meshVec X.d q) = X.pos N y ∨
      (X.pos N y ∉ tsupport f ∧ X.pos N (shiftSite (total X N d q) y) - (meshVec (P.tr.a N) d + meshVec X.d q) ∉ tsupport f) := by
  set v := meshVec (P.tr.a N) d + meshVec X.d q with hv
  set e := total X N d q with he
  have v_eq (μ : Fin 4) : v μ = P.tr.a N * (e (μ - 1) : ℝ) := vec_eq X N d q μ
  rw [tsupport_shiftT] at hg
  by_cases hx : ∀ μ, 0 ≤ ((coord y μ).val : ℤ) + e μ ∧ ((coord y μ).val : ℤ) + e μ < ((2 * X.size N : ℕ) : ℤ)
  · left
    have hc := (translate_inner hx).2
    ext μ
    change X.pos N (shiftSite e y) μ - v μ = _
    rw [pos_eq, pos_eq, v_eq]
    have : ((coord (shiftSite e y) (μ - 1)).val : ℝ) = (coord y (μ - 1)).val + e (μ - 1) := by exact_mod_cast hc (μ - 1)
    rw [this]; ring
  · right
    refine ⟨fun p => hx fun μ => ?_, fun p => hx fun μ => ?_⟩
    · have b := hg (show X.pos N y + v ∈ _ by rw [Set.mem_preimage, add_sub_cancel_right]; exact p) (μ + 1)
      refine coord_cube X ?_
      have h : (X.pos N y + v) (μ + 1) = P.tr.a N * ((((coord y μ).val + e μ : ℤ) : ℝ) - X.size N) := by
        change X.pos N y (μ + 1) + v (μ + 1) = _
        rw [pos_eq, v_eq, add_sub_cancel_right]; push_cast; ring
      rwa [h] at b
    · have b := hf p (μ + 1)
      have h : (X.pos N (shiftSite e y) - v) (μ + 1) = P.tr.a N * ((((coord (shiftSite e y) μ).val - e μ : ℤ) : ℝ) - X.size N) := by
        change X.pos N (shiftSite e y) (μ + 1) - v (μ + 1) = _
        rw [pos_eq, v_eq, add_sub_cancel_right]; push_cast; ring
      rw [h] at b
      have b' := coord_cube X b
      have c : ((coord (shiftSite e y) μ).val : ℤ) = (coord y μ).val + e μ - ((2 * X.size N : ℕ) : ℤ) * wraps _ (e μ) (coord y μ) := by
        rw [coord_shift, add_cls]
      have l := (coord y μ).isLt
      have l' := (coord (shiftSite e y) μ).isLt
      have w : wraps (2 * X.size N) (e μ) (coord y μ) = 0 :=
        no_wrap (n := ((2 * X.size N : ℕ) : ℤ)) (a := (coord y μ).val) (Int.natCast_nonneg _) (by exact_mod_cast l) b'.1 b'.2 (by rw [c]; ring)
      rw [w] at c
      omega

/-- The mean value in A. -/
theorem mean_eq {i : ℕ} (N : ℕ) (hs : 2 * X.d ≤ P.tr.side i) (V : Label) (f : Test) (d q : Fin 4 → ℤ) (hf : tsupport (f : E4 → ℂ) ⊆ cube X.d)
    (hg : tsupport (BoundsSplit.shiftT (meshVec (P.tr.a N) d + meshVec X.d q) f : E4 → ℂ) ⊆ cube X.d) :
    LatticeGap.expect (P.tr.β i N) 0 (X.R0.smear i N V (BoundsSplit.shiftT (meshVec (P.tr.a N) d + meshVec X.d q) f)) =
      LatticeGap.expect (P.tr.β i N) 0 (X.R0.smear i N V f) := by
  have box {h : Test} (hh : tsupport (h : E4 → ℂ) ⊆ cube X.d) : InBox P.tr i h := fun x hx μ => (hh hx μ).trans_le (by linarith)
  refine mean_translate X.R0 i N V (total X N d q) (fun x => ?_) (box hf) (box hg) _ _
  rw [shiftT_apply]
  congr 2
  ext μ
  exact vec_eq X N d q μ

/-- **Node 9.** -/
theorem fieldMove : FieldMove := by
  intro P X i N hs V f d q hf hg U
  unfold Auxiliary.field
  rw [map_sub, AlgHom.commutes, mean_eq X N hs V f d q hf hg, map_sum, ← Equiv.sum_comp (shiftSite (total X N d q))]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul]
  congr 1
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_smul, profile_shift (shiftT_apply _ f), poly_total X N d q _ U y _ (ren_turn X.R0 i N V γ)]
  rcases site_cases X N hf hg y with h | ⟨h1, h2⟩
  · rw [h]
  · rw [profile_zero h1, profile_zero h2, zero_smul]

example : FieldMove := fieldMove

end Recon.Torus
#print axioms Recon.Torus.fieldMove
