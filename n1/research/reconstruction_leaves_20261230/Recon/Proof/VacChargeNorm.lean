import Recon.Proof.VacTools
/-! The node `ChargeNorm`: the norms of the charge on the vacuum are a double lattice sum of a function with finite support and sum zero. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac
namespace CN
variable {T : Theory}

theorem ev_add (A B : Module.End ℂ T.U.smooth) : ev T (A + B) = ev T A + ev T B := by simp [ev, inner_add_right]

theorem ev_zero : ev T 0 = 0 := by simp [ev]

theorem ev_sum {ι : Type*} (s : Finset ι) (A : ι → Module.End ℂ T.U.smooth) : ev T (∑ i ∈ s, A i) = ∑ i ∈ s, ev T (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ev_add, ih]

/-- The vacuum value of the anticommutator, with `J̄` moved by the lattice point. -/
def co (T : Theory) (J Jb : T.L) (g : Test) (m : Fin 3 → ℤ) : ℂ :=
  ev T (T.field Jb (Deriv.tr (pt m) g) * T.field J g + T.field J g * T.field Jb (Deriv.tr (pt m) g))

theorem co_sub (hf : Fields T) (J Jb : T.L) (g : Test) (k l : Fin 3 → ℤ) :
    ev T (T.field Jb (Deriv.tr (pt k) g) * T.field J (Deriv.tr (pt l) g) + T.field J (Deriv.tr (pt l) g) * T.field Jb (Deriv.tr (pt k) g)) = co T J Jb g (k - l) := by
  rw [co, ev_add, ev_add, index hf]
  congr 1
  rw [← ev_moved hf J Jb (pt l) g (Deriv.tr (pt (k - l)) g)]
  congr 3
  ext x
  have p : Recon.Vac.pt k = Recon.Vac.pt l + Recon.Vac.pt (k - l) := by
    ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [Recon.Vac.pt]
  simp [p, sub_sub]

theorem double (hf : Fields T) (J Jb : T.L) (g : Test) (s : Finset (Fin 3 → ℤ)) :
    ev T (T.field Jb (∑ k ∈ s, Deriv.tr (pt k) g) * T.field J (∑ k ∈ s, Deriv.tr (pt k) g) +
      T.field J (∑ k ∈ s, Deriv.tr (pt k) g) * T.field Jb (∑ k ∈ s, Deriv.tr (pt k) g)) = ∑ k ∈ s, ∑ l ∈ s, co T J Jb g (k - l) := by
  rw [ev_add, map_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => T.field J _ * T.field Jb _)]
  simp only [ev_sum, ← Finset.sum_add_distrib, ← ev_add, co_sub hf]

theorem row (J Jb : T.L) (g : Test) (s : Finset (Fin 3 → ℤ)) :
    ev T (T.field Jb (∑ k ∈ s, Deriv.tr (pt k) g) * T.field J g + T.field J g * T.field Jb (∑ k ∈ s, Deriv.tr (pt k) g)) = ∑ k ∈ s, co T J Jb g k := by
  rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ev_sum]; rfl

theorem sum_real {ι : Type*} (s : Finset ι) (f : ι → Test) (h : ∀ i x, conj (f i x) = f i x) (x : E4) : conj ((∑ i ∈ s, f i) x) = (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s q ih => rw [Finset.sum_insert q, SchwartzMap.add_apply, map_add, h, ih]

/-- Lattice translates far away are spacelike to the test. -/
theorem far {g : Test} (hg : HasCompactSupport g) : ∃ N : ℕ, ∀ m : Fin 3 → ℤ, m ∉ box N → Spacelike (Deriv.tr (pt m) g) g := by
  obtain ⟨ρ, hρ⟩ := hg.isCompact.isBounded.exists_norm_le
  have co (x) (hx : x ∈ tsupport g) (μ : Fin 4) : |x μ| ≤ ρ := (PiLp.norm_apply_le x μ).trans (hρ x hx)
  refine ⟨⌈4 * ρ⌉₊, fun m hm x hx y hy => ?_⟩
  have hx' : x - pt m ∈ tsupport g := by
    refine map_mem_closure (f := fun z : E4 => z - pt m) (by fun_prop) hx fun z hz => ?_
    simpa using hz
  obtain ⟨i, hi⟩ : ∃ i, (⌈4 * ρ⌉₊ : ℤ) < |m i| := by
    by_contra h
    push_neg at h
    exact hm (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (h i)))
  have hi' : 4 * ρ < |(m i : ℝ)| := (Nat.le_ceil _).trans_lt (by exact_mod_cast hi)
  have a0 := abs_le.1 (co _ hx' 0)
  have b0 := abs_le.1 (co _ hy 0)
  have a1 := abs_le.1 (co _ hx' i.succ)
  have b1 := abs_le.1 (co _ hy i.succ)
  simp only [PiLp.sub_apply, pt, WithLp.equiv_symm_pi_apply, Fin.cons_zero, Fin.cons_succ, sub_zero] at a0 a1
  have s : (x i.succ - y i.succ) ^ 2 ≤ spaceSq (x - y) :=
    Finset.single_le_sum (f := fun k : Fin 3 => (x - y) k.succ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le (sq_lt_sq.2 ?_) s
  have h0 : |x 0 - y 0| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : |(m i : ℝ)| - 2 * ρ ≤ |x i.succ - y i.succ| := by
    have t : |(m i : ℝ)| ≤ |x i.succ - y i.succ| + |y i.succ - (x i.succ - m i)| := by
      refine le_trans (le_of_eq ?_) (abs_add _ _); congr 1; ring
    have : |y i.succ - (x i.succ - m i)| ≤ 2 * ρ := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  linarith

theorem box_mono {a b : ℕ} (h : a ≤ b) : box a ⊆ box b := fun m hm => by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
  intro i; have := hm i; omega

end CN

open CN in
/-- **`ChargeNorm`**, from `LatticeSum` and `Partition`. -/
theorem chargeNorm (hL : LatticeSum) (hP : Partition) : ChargeNorm := by
  intro T hf loc J Jb h
  obtain ⟨g, b, cg, re, prof⟩ := hP
  obtain ⟨N, hN⟩ := far cg
  have out (M : ℕ) (hM : N ≤ M) : support (co T J Jb g) ⊆ (box M : Set (Fin 3 → ℤ)) := fun m hm => by
    by_contra k
    refine hm ?_
    have s := hN m fun q => k (box_mono hM q)
    rw [co, loc.local_odd Jb J h.oddb h.odd _ _ s, neg_add_cancel, ev_zero]
  obtain ⟨ρ, hρ⟩ := WardProof.inDiamond_of_compact g cg
  have zero : ∑ᶠ m, co T J Jb g m = 0 := by
    let r : ℝ := max 0 (2 * ρ + 1) + 1
    obtain ⟨M, hM⟩ := exists_nat_ge (r + b)
    rw [finsum_eq_sum_of_support_subset _ (out (max N M) (le_max_left _ _)), ← CN.row]
    refine h.zero g _ ρ 1 r hρ ?_ (prof _ r (by positivity) (hM.trans (by exact_mod_cast le_max_right N M)))
    have := le_max_right 0 (2 * ρ + 1)
    simp only [r]; linarith
  obtain ⟨C, hC⟩ := hL (co T J Jb g) ((box N).finite_toSet.subset (out N le_rfl)) zero
  refine ⟨C, b, fun n => ∑ k ∈ box n, Deriv.tr (pt k) g, fun n => ⟨prof n, ?_⟩⟩
  have real : ∀ x, conj ((∑ k ∈ box n, Deriv.tr (pt k) g : Test) x) = (∑ k ∈ box n, Deriv.tr (pt k) g : Test) x :=
    sum_real _ _ fun k x => by simp [re]
  have e := norms hf h.star real
  rw [double hf, order, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  refine le_trans (le_of_eq ?_) (hC n)
  have e2 := congrArg norm e
  rw [norm_neg] at e2
  rw [← e2]
  norm_cast
  exact (abs_of_nonneg (by positivity)).symm

example : LatticeSum → Partition → ChargeNorm := chargeNorm

end Recon.Vac
