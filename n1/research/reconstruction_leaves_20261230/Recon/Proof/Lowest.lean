import Recon.Proof.WeightTools

/-!
# Fields of a lowest left weight

`s ↦ rot (lo s) V` is a polynomial. The coefficient of `s ^ m` has the weight `(l - 2 m, r)`, so it vanishes for `m ≠ 0`.
-/

noncomputable section

open GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Free

theorem lowest : Lowest := by
  intro T sp ro n l r V hV w low
  haveI := sp.dim_finite n
  obtain ⟨s, X, hX, e⟩ := Sl2.taylor (left_poly ro) (fun A v hv => ro.rot_dim (A, 1) n v hv) hV Sl2.lo 1 !![0, 0; 1, 0] fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.lo]
  have z0 : ∀ j ∈ s, j ≠ 0 → X j = 0 := fun j hj j0 => by
    refine low (l - 2 * j) (by omega) (X j) (hX j) fun x y => ?_
    have x0 : (x : ℂ) ≠ 0 := x.ne_zero
    rw [← sub_eq_zero]
    refine (smul_eq_zero.1 (Sl2.pow_zero' (s := s) (Y := fun j => ((x : ℂ) ^ (2 * j)) • (T.rot (Sl2.dg x, Sl2.dg y) (X j) -
      (ch (l - 2 * j) x * ch r y) • X j)) (fun t => ?_) j hj)).resolve_left (pow_ne_zero _ x0)
    have a : T.rot (Sl2.dg x, Sl2.dg y) (T.rot (Sl2.lo (x ^ 2 * t), 1) V) = T.rot (Sl2.lo t, 1) (T.rot (Sl2.dg x, Sl2.dg y) V) := by
      rw [rot_mul, rot_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, Sl2.dg_lo, mul_one, one_mul]
    rw [w, map_smul, ← left_apply, ← left_apply, e, e, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a
    rw [← a]
    refine Finset.sum_congr rfl fun k _ => ?_
    have q : (x : ℂ) ^ (2 * k) * ch (l - 2 * k) x = ch l x := by
      have : x ^ (2 * k) * x ^ (l - 2 * (k : ℤ)) = x ^ l := by rw [← zpow_natCast, ← _root_.zpow_add]; congr 1; push_cast; ring
      rw [ch, ch, ← this]; push_cast; rfl
    beta_reduce
    rw [map_smul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_pow, ← pow_mul, show ((x ^ l : ℂˣ) : ℂ) = _ from q.symm]
    congr 2 <;> ring
  have c (t : ℂ) : left T (Sl2.lo t) V = ∑ j ∈ s, if j = 0 then X 0 else 0 := by
    rw [e]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with h
    · simp [h]
    · rw [z0 j hj h, smul_zero]
  intro t
  rw [← left_apply, c t, ← c 0, Sl2.lo_zero, map_one]; rfl

example : Lowest := lowest

end Recon.Free
