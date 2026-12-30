import Paper.ChiralBlock
import Paper.MassSeries

/-! # A product of chiral bilinears selects disjoint events

Two insertions may share a site if their chiralities differ.
Repeated copies at the same site and chirality require contacts. -/

namespace Paper.PairFlip
open Matrix
noncomputable section
variable {N : ℕ+} {k : ℕ}

/-- In the order of `pairs` the right spin pair is reversed. -/
lemma bilinear (x : Lattice N) (U : GaugeField (N*2)) (u : Bool) :
    latticeField x U (.bilinear u) =
      (2:ℂ) • ∑ a : Fin 3, (pair (pairs N) (x,a,u)-1) := by
  have e (a : Fin 3) :
      ∑ α, ∑ β, (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β •
        (gluino (x,α,a)*gluino (x,β,a)) = (2:ℂ) • pair (pairs N) (x,a,u) := by
    change (∑ α, ∑ β, _ • (gen (x,α,a)*gen (x,β,a))) = _
    simp only [FlatMode.half,Fin.sum_univ_four]
    cases u
    · simp [pair,pairs]
      rw [gen_swap (x,(2:Fin 4),a)]
      module
    · simp [pair,pairs]
      rw [gen_swap (x,(1:Fin 4),a)]
      module
  have c : (6:ℂ) • (1:Grassmann N) = (6:ℕ) • (1:Grassmann N) := by
    simpa only [Nat.cast_ofNat] using Nat.cast_smul_eq_nsmul ℂ 6 (1:Grassmann N)
  rw [latticeField,← c,Finset.sum_sub_distrib,smul_sub,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Finset.smul_sum]
  have a : (2:ℂ) • ((3:ℕ) • (1:Grassmann N)) = (6:ℂ) • (1:Grassmann N) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]; norm_num
  rw [a]
  congr 1
  simp only [← e]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (x : Fin k → Lattice N × Bool)
def pick (a : Fin k → Fin 3) : Finset (Pair N) :=
  Finset.univ.image fun j => ((x j).1,a j,(x j).2)

lemma card_pick (h : Function.Injective x) (a : Fin k → Fin 3) : (pick x a).card=k := by
  have t : Function.Injective (fun j => ((x j).1,a j,(x j).2)) := by
    intro i j e
    exact h (congrArg (fun w : Pair N => (w.1,w.2.2)) e)
  rw [pick,Finset.card_image_of_injective _ t,Finset.card_univ,Fintype.card_fin]

lemma pick_injective (h : Function.Injective x) : Function.Injective (pick x) := by
  intro a b e
  funext j
  have m : ((x j).1,a j,(x j).2) ∈ pick x a := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [e] at m
  obtain ⟨i,_,t⟩ := Finset.mem_image.mp m
  have z := h (congrArg (fun w : Pair N => (w.1,w.2.2)) t)
  subst i
  exact (congrArg (fun w : Pair N => w.2.1) t).symm

/-- Expand the actual word in its original order. -/
theorem select (h : Function.Injective x) (U : GaugeField (N*2)) :
    (List.ofFn fun j => latticeField (x j).1 U (.bilinear (x j).2)).prod =
    (2:ℂ)^k • ∑ a : Fin k → Fin 3, term (pairs N) (pick x a) := by
  induction k with
  | zero => simp [pick,term_empty]
  | succ k ih =>
    let y : Fin k → Lattice N × Bool := fun j => x j.succ
    have hy : Function.Injective y := h.comp (Fin.succ_injective _)
    let f := Fin.consEquiv (fun _ : Fin (k+1) => Fin 3)
    have z (b : Fin 3) (a : Fin k → Fin 3) :
        term (pairs N) (pick x (f (b,a))) =
        (pair (pairs N) ((x 0).1,b,(x 0).2)-1)*term (pairs N) (pick y a) := by
      have e : pick x (f (b,a)) = insert ((x 0).1,b,(x 0).2) (pick y a) := by
        ext w
        simp only [pick,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,
          Fin.exists_fin_succ,y,f,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
        simp [eq_comm]
      rw [e]
      apply term_insert
      intro p
      obtain ⟨i,_,q⟩ := Finset.mem_image.mp p
      have r : x i.succ = x 0 := congrArg (fun w : Pair N => (w.1,w.2.2)) q
      exact Fin.succ_ne_zero i (h r)
    rw [List.ofFn_succ,List.prod_cons,bilinear,ih y hy,smul_mul_smul_comm,← pow_succ']
    congr 1
    rw [← f.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (z b a).symm

end
end Paper.PairFlip
