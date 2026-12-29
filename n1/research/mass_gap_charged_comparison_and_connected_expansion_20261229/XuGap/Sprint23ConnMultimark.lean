import XuGap.Sprint23AbsolutePairs

/-! The regular intersection contribution at every number of marked
occurrences, in rooted rather than hit costs. Includes a finite example
where separated insertions interact only through the common unmarked gas. -/
noncomputable section
namespace XuGap.Sprint23
open Finset
variable {I J V O R : Type*} [DecidableEq V] [DecidableEq O] [NormedCommRing R]
variable {u v C : ℝ} {X : I → Finset V} {A : Finset I} {o : I → O} {n : I → ℕ}

theorem prod_scale {T : Type*} (ps : List T) (d : T → ℝ) (c : ℝ) :
    (ps.map fun p => c*d p).prod = c^ps.length * (ps.map d).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,ih]
    ring

omit [DecidableEq V] in
theorem left_cover (hu : 0 ≤ u) (hv : 2*u*v ≤ 1)
    (B : Finset J) (p : J → R) (Y : J → Finset V) (l : J → ℕ)
    (hy : ∀ j ∈ B, ((Y j).card:ℝ) ≤ v*l j) :
    (∑ j ∈ B, ‖p j‖ * (1+2*u)^(Y j).card) ≤
      ∑ j ∈ B, ‖p j‖ * Real.exp (l j:ℝ) :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cover_weight hu hv (hy j hj)) (norm_nonneg _)

variable [NormOneClass R] [HasSummableGeomSeries R]

/-- Quadratic remainder of the rooted logarithmic insertion, after removing
the term with just its distinguished occurrence. The other increments are
unrestricted in degree and can overlap. -/
theorem conn_remainder (hu : 0 < u) (hu' : u ≤ 1) (hv : 2*u*v ≤ 1)
    (hC : 0 ≤ C) (hc : Cover A X o n v C)
    (a q : I → R) {g₀ g : ℝ} (h₀ : 0 ≤ g₀) (hg : 0 ≤ g)
    (ha : rooted A o n a g₀) (hq : rooted A o n q g)
    (hs : 300*C*g₀ ≤ u/16) (ht : 300*C*g ≤ u/16)
    (B : Finset J) (p : J → R) (Y : J → Finset V) (l : J → ℕ)
    (hy : ∀ j ∈ B, ((Y j).card:ℝ) ≤ v*l j)
    (hp : (∑ j ∈ B, ‖p j‖ * Real.exp (l j:ℝ)) ≤ g) :
    (∑ j ∈ B, ‖p j * (avoid X (a+q) A (Y j) - avoid X a A (Y j))‖) ≤
      (2400*C/u) * g^2 := by
  have h := rooted_remainder B Y p hu hu' hc.live a q (by positivity) ht
    (fun x => (hit_budget _ _ _ _ _ x hu.le hv hc.size hC h₀ ha (hc.count x)).trans hs)
    (fun x => hit_budget _ _ _ _ _ x hu.le hv hc.size hC hg hq (hc.count x))
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (show 8*(300*C*g)/u*g ≤ 2400*C/u*g^2 by exact le_of_eq (by ring)))
  refine le_trans ?_ ((left_cover hu.le hv B p Y l hy).trans hp)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (norm_nonneg _)

variable [NormedAlgebra ℝ R]

/-- With k = ps.length + 1, the left derivative designates one of k
positions. The other slots are polarized with the divisor (k-1)!.
Only the unmarked cost g₀ must be small. -/
theorem conn_multilinear (hu : 0 < u) (hu' : u ≤ 1) (hv : 2*u*v ≤ 1)
    (hC : 0 ≤ C) (hc : Cover A X o n v C)
    (a : I → R) {g₀ : ℝ} (h₀ : 0 ≤ g₀) (ha : rooted A o n a g₀) (hs : 300*C*g₀ ≤ u/16)
    (B : Finset J) (p : J → R) (Y : J → Finset V) (l : J → ℕ)
    (hy : ∀ j ∈ B, ((Y j).card:ℝ) ≤ v*l j)
    (d : (I → R) → ℝ) (ps : List (I → R))
    (hp : ∀ q ∈ ps, fresh q ∧ 0 ≤ d q ∧ rooted A o n q (d q)) :
    (∑ j ∈ B, ‖p j * mixed X A (Y j) ps a‖ / ps.length.factorial) ≤
      (9600 * Real.exp 1 * C / u)^ps.length * (ps.map d).prod *
        ∑ j ∈ B, ‖p j‖ * Real.exp (l j:ℝ) := by
  have h := rooted_polarized B Y p hu hu' hc.live (fun q => 300*C*d q) ps
    (fun q hq => ⟨(hp q hq).1,mul_nonneg (by positivity) (hp q hq).2.1,
      fun x => hit_budget _ _ _ _ _ x hu.le hv hc.size hC (hp q hq).2.1 (hp q hq).2.2 (hc.count x)⟩)
    a (fun x => (hit_budget _ _ _ _ _ x hu.le hv hc.size hC h₀ ha (hc.count x)).trans hs)
  rw [prod_scale, ← mul_assoc, ← mul_pow,
    show 32*Real.exp 1/u*(300*C) = 9600*Real.exp 1*C/u by ring] at h
  have hd : 0 ≤ (ps.map d).prod := by
    apply List.prod_nonneg
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact (hp q hq).2.1
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (left_cover hu.le hv B p Y l hy)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)

/-- One unmarked component meeting both disjoint marks. The direct
coefficient before regular division is 1 and yet the connected value
is nonzero for every nonzero t other than the singular point. -/
theorem one_bridge (t : ℝ) (ht : 1+t ≠ 0) :
    pairKernel (fun _ : Unit => ({false,true} : Finset Bool)) (fun _ => t)
      {()} {false} {true} = t / (1+t)^2 := by
  have h0 (D : Finset Bool) (hd : ¬ Disjoint ({false,true} : Finset Bool) D) :
      free (fun _ : Unit => ({false,true} : Finset Bool)) {()} D = ∅ := by
    exact filter_eq_empty_iff.mpr (fun _ _ => hd)
  unfold pairKernel avoid
  rw [if_pos (by simp), h0 _ (by simp), h0 _ (by simp), h0 _ (by simp),
    show ({()} : Finset Unit) = insert () ∅ by simp, gas_insert _ _ (not_mem_empty _)]
  simp [free,gas,packs,Ring.inverse_eq_inv]
  field_simp
  ring_nf
  simp

end XuGap.Sprint23
#print axioms XuGap.Sprint23.prod_scale
#print axioms XuGap.Sprint23.left_cover
#print axioms XuGap.Sprint23.conn_remainder
#print axioms XuGap.Sprint23.conn_multilinear
#print axioms XuGap.Sprint23.one_bridge
