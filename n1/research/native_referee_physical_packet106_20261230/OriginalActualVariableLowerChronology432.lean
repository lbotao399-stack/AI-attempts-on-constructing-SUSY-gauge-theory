import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Actual original variable lower marked chronology16:45:24.
   Each occurrence keeps real free labels. The designated highest
   actual matching start belongs to exactly one block of every
   proper partition. Store degree-zero measured free labels too.
   The original all-array local numerical producer remains separate. -/
namespace OriginalActualVariableLowerChronology
open scoped BigOperators

theorem singleton_marker_gain (q f omega : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (hB : f 0≤B) (h0 : omega 0=1)
    (hq : ∀ j<N, 0≤q j)
    (hΩ : ∀ j<N, omega (j+1)=q j*omega j)
    (hf : ∀ j<N, f (j+1)≤q j*f j) :
    f N≤B*omega N := by
  induction N with
  | zero => simpa [h0] using hB
  | succ N ih =>
    have h := ih (fun j hj => hq j (Nat.lt_trans hj (Nat.lt_succ_self N)))
      (fun j hj => hΩ j (Nat.lt_trans hj (Nat.lt_succ_self N)))
      (fun j hj => hf j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    calc
      f (N+1)≤q N*f N := hf N (Nat.lt_succ_self N)
      _≤q N*(B*omega N) := mul_le_mul_of_nonneg_left h (hq N (Nat.lt_succ_self N))
      _=B*omega (N+1) := by rw [hΩ N (Nat.lt_succ_self N)]; ring

/-- Descending physical order reindexed by the number of actual
    adjacent steps. Normalized local envelope absorbs the slow
    variation once per local forcing, not a product of global constants. -/
theorem local_normalized_convolution (q f y p : ℕ→ℝ) (N : ℕ)
    (ρ C B : ℝ) (hρ1 : ρ<1) (hC : 0≤C) (hB : 0≤B)
    (hinit : y 0≤B*p 0)
    (hp : ∀ j, 0≤p j)
    (hq : ∀ j<N, 0≤q j)
    (hqp : ∀ j<N, q j*p j≤ρ*p (j+1))
    (hforce : ∀ j<N, f j≤C*p (j+1))
    (hrec : ∀ j<N, y (j+1)≤q j*y j+f j) :
    y N≤(B+C/(1-ρ))*p N := by
  let D := B+C/(1-ρ)
  have hd : 0≤D := add_nonneg hB (div_nonneg hC (sub_nonneg.mpr hρ1.le))
  have hdB : B≤D := by dsimp [D]; linarith [div_nonneg hC (sub_nonneg.mpr hρ1.le)]
  have hdq : D*ρ+C≤D := by
    dsimp [D]
    have hqC : (C/(1-ρ))*(1-ρ)=C := by field_simp [show 1-ρ≠0 by linarith]
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hρ1.le)]
  have hcap : ∀ j≤N, y j≤D*p j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hinit.trans (mul_le_mul_of_nonneg_right hdB (hp 0))
    | succ j ih =>
      intro hj
      have hjN : j<N := Nat.lt_of_succ_le hj
      have hprev := ih (Nat.le_of_lt hjN)
      calc
        y (j+1)≤q j*y j+f j := hrec j hjN
        _≤q j*(D*p j)+C*p (j+1) :=
          add_le_add (mul_le_mul_of_nonneg_left hprev (hq j hjN)) (hforce j hjN)
        _=D*(q j*p j)+C*p (j+1) := by ring
        _≤D*(ρ*p (j+1))+C*p (j+1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hqp j hjN) hd) le_rfl
        _=(D*ρ+C)*p (j+1) := by ring
        _≤D*p (j+1) := mul_le_mul_of_nonneg_right hdq (hp (j+1))
  exact hcap N le_rfl

/-- R is the actual positive fourth root of L, u=L^η. The original
   Joined homogeneous two-free or higher degree has λ L≤u.
   A designated-mark gain q=L^-3/4 is divided once. -/
theorem actual_joined_marker_gain (R u lam ρ : ℝ)
    (hR : 0<R) (hu : u≤ρ*R) (hlam : lam*R^4≤u) :
    lam*R^3≤ρ := by
  apply (le_of_mul_le_mul_left ?_ hR)
  calc
    R*(lam*R^3)=lam*R^4 := by ring
    _≤u := hlam
    _≤R*ρ := by simpa [mul_comm] using hu

/-- For one free odd label the original λ₁≤u. Positive mass
    degree contributes 1/L, giving the same normalized marked gain. -/
theorem actual_singleton_mass_marker_gain (R u lam ρ : ℝ)
    (hR : 0<R) (hu : u≤ρ*R) (hlam : lam≤u) :
    lam*R^3/R^4≤ρ := by
  apply (div_le_iff₀ (pow_pos hR 4)).2
  calc
    lam*R^3≤u*R^3 := mul_le_mul_of_nonneg_right hlam (pow_nonneg hR.le 3)
    _≤(ρ*R)*R^3 := mul_le_mul_of_nonneg_right hu (pow_nonneg hR.le 3)
    _=ρ*R^4 := by ring

/-- Last actual midpoint reference coordinate x_r, no constant-ratio
    plateau or integer time midpoint. The exponent after the reset
    retains rate 3/8−η on physical reference distance. -/
theorem actual_physical_midpoint_exponent (xs xr xt eta : ℝ)
    (heta : 0≤eta) (hr : 2*xr≤xt+xs) :
    -(3/4:ℝ)*(xt-xr)+2*eta*(xr-xs) ≤ -(3/8-eta)*(xt-xs) := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤(3/4:ℝ)+2*eta by linarith)
    (show xr-(xt+xs)/2≤0 by linarith)]

section Partition
variable {I : Type*} [DecidableEq I]

theorem distinguished_block_exists_unique (S : Finset I) (P : Finset (Finset I)) (i : I)
    (hi : i∈S) (hcover : P.biUnion id=S)
    (hdis : ∀ A∈P, ∀ B∈P, A≠B → Disjoint A B) :
    ∃! A : Finset I, A∈P ∧ i∈A := by
  rw [← hcover] at hi
  obtain ⟨A,hA,hAi⟩ := Finset.mem_biUnion.mp hi
  refine ⟨A,⟨hA,hAi⟩,?_⟩
  intro B hB
  by_contra hne
  exact (Finset.disjoint_left.mp (hdis B hB.1 A hA hne) hB.2 hAi)

theorem distinguished_block_product (P : Finset (Finset I)) (A : Finset I)
    (f p : Finset I→ℝ) (omega : ℝ) (hA : A∈P)
    (hf : ∀ B∈P, 0≤f B) (hp : ∀ B∈P, 0≤p B)
    (hmark : f A≤omega*p A)
    (hother : ∀ B∈P, B≠A → f B≤p B) :
    (∏ B∈P,f B) ≤ omega*(∏ B∈P,p B) := by
  have hP : ∀ B∈P.erase A, B∈P := fun _ h => Finset.mem_of_mem_erase h
  have hprod : (∏ B∈P.erase A,f B)≤∏ B∈P.erase A,p B :=
    Finset.prod_le_prod (fun B hB => hf B (hP B hB))
      (fun B hB => hother B (hP B hB) (Finset.ne_of_mem_erase hB))
  have hnon : 0≤∏ B∈P.erase A,p B := Finset.prod_nonneg (fun B hB => hp B (hP B hB))
  have hAf : 0≤f A := hf A hA
  rw [← Finset.prod_erase_mul _ _ hA, ← Finset.prod_erase_mul _ _ hA]
  calc
    (∏ B∈P.erase A,f B)*f A≤(∏ B∈P.erase A,p B)*f A :=
      mul_le_mul_of_nonneg_right hprod hAf
    _≤(∏ B∈P.erase A,p B)*(omega*p A) := mul_le_mul_of_nonneg_left hmark hnon
    _=omega*((∏ B∈P.erase A,p B)*p A) := by ring

/-- All actual fixed-label proper partitions. The label's decay is
    present in one real block of each product, not every block and
    not a bound for independent scalar expectations. -/
theorem actual_complete_partition_marker (S : Finset I) (Ps : Finset (Finset (Finset I)))
    (i : I) (hi : i∈S) (f p : Finset I→ℝ) (omega : ℝ)
    (hcover : ∀ P∈Ps, P.biUnion id=S)
    (hdis : ∀ P∈Ps, ∀ A∈P, ∀ B∈P, A≠B → Disjoint A B)
    (hf : ∀ P∈Ps,∀ A∈P,0≤f A)
    (hp : ∀ P∈Ps,∀ A∈P,0≤p A)
    (hmark : ∀ P∈Ps,∀ A∈P,i∈A → f A≤omega*p A)
    (hother : ∀ P∈Ps,∀ A∈P,i∉A → f A≤p A) :
    (∑ P∈Ps,∏ A∈P,f A)≤omega*(∑ P∈Ps,∏ A∈P,p A) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro P hP
  obtain ⟨A,hA,huni⟩:=distinguished_block_exists_unique S P i hi (hcover P hP) (hdis P hP)
  apply distinguished_block_product P A f p omega hA.1 (hf P hP) (hp P hP)
    (hmark P hP A hA.1 hA.2)
  intro B hB hne
  apply hother P hP B hB
  intro hiB
  exact hne (huni B ⟨hB,hiB⟩)
end Partition

#print axioms singleton_marker_gain
#print axioms local_normalized_convolution
#print axioms actual_joined_marker_gain
#print axioms actual_singleton_mass_marker_gain
#print axioms actual_physical_midpoint_exponent
#print axioms distinguished_block_exists_unique
#print axioms distinguished_block_product
#print axioms actual_complete_partition_marker
end OriginalActualVariableLowerChronology
