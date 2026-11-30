import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Finite algebra of the dense rough witness and matching bound.
The compact group chord metric and the physical same-law covariance
decay are source-pinned analytic inputs.  This file formalizes the
geometric counting and matching regrouping; it does not infer posterior
mixing or a connected-support price in dense rough output. -/
namespace DenseRoughScope
open scoped BigOperators

/-- Unit quaternion i,j have i²=j²=−1 and anticommute.  Their
commutator is central −1, without invoking numerical rotations. -/
theorem quaternion_commutator {R : Type*} [Ring R] (i j : R)
    (hi : i*i = -1) (hj : j*j = -1) (hij : i*j = -(j*i)) :
    i*j*(-i)*(-j) = -1 := by
  have hji : j*i = -(i*j) := by rw [hij]; simp
  calc
    _ = i*(j*i)*j := by noncomm_ring
    _ = i*(-(i*j))*j := by rw [hji]
    _ = -((i*i)*(j*j)) := by noncomm_ring
    _ = _ := by rw [hi,hj]; simp

section MetricGroup
variable {G : Type*} [Group G]

/-- Two-factor telescope for a bi-invariant group distance. -/
theorem two_factor_telescope (d : G → G → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hl : ∀ x y z, d (z*x) (z*y) = d x y)
    (hr : ∀ x y z, d (x*z) (y*z) = d x y)
    (a b a' b' : G) :
    d (a*b) (a'*b') ≤ d a a' + d b b' := by
  have h := htri (a*b) (a'*b) (a'*b')
  rwa [hr, hl] at h

/-- The two inverse-oriented edges of an actual four-link plaquette
cost exactly the same oriented chord differences. -/
theorem plaquette_telescope (d : G → G → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hl : ∀ x y z, d (z*x) (z*y) = d x y)
    (hr : ∀ x y z, d (x*z) (y*z) = d x y)
    (hi : ∀ x y : G, d x⁻¹ y⁻¹ = d x y)
    (a b c e a' b' c' e' : G) :
    d (a*b*c⁻¹*e⁻¹) (a'*b'*c'⁻¹*e'⁻¹) ≤
      d a a' + d b b' + d c c' + d e e' := by
  have h₁ := two_factor_telescope d htri hl hr a b a' b'
  have h₂ := two_factor_telescope d htri hl hr (a*b) c⁻¹ (a'*b') c'⁻¹
  have h₃ := two_factor_telescope d htri hl hr (a*b*c⁻¹) e⁻¹ (a'*b'*c'⁻¹) e'⁻¹
  rw [hi] at h₂ h₃
  linarith

theorem dense_face_deficit (d : G → G → ℝ)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hl : ∀ x y z, d (z*x) (z*y) = d x y)
    (hr : ∀ x y z, d (x*z) (y*z) = d x y)
    (hi : ∀ x y : G, d x⁻¹ y⁻¹ = d x y)
    (a b c e a' b' c' e' : G) (τ : ℝ)
    (hflat : d (a*b*c⁻¹*e⁻¹) 1 = 2)
    (hhealthy : d (a'*b'*c'⁻¹*e'⁻¹) 1 ≤ τ) :
    2-τ ≤ d a a' + d b b' + d c c' + d e e' := by
  have ht := htri (a*b*c⁻¹*e⁻¹) (a'*b'*c'⁻¹*e'⁻¹) 1
  rw [hflat] at ht
  have hp := plaquette_telescope d htri hl hr hi a b c e a' b' c' e'
  linarith
end MetricGroup

section Torus
variable {α : Type*} [Fintype α]

/-- With the two coordinate translations represented by finite
permutations, every positive edge of the 12-plane occurs exactly
TWICE in the full plaquette-distance sum. No boundary loss. -/
theorem twice_face_incidence (e₁ e₂ : α ≃ α) (d : α×Bool → ℝ) :
    (∑ x, (d (x,false)+d (e₁ x,true)+d (e₂ x,false)+d (x,true))) =
      2*∑ b : α×Bool, d b := by
  simp_rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [e₁.sum_comp (fun x => d (x,true)), e₂.sum_comp (fun x => d (x,false))]
  rw [Finset.sum_add_distrib]
  ring

theorem dense_total_distance (e₁ e₂ : α ≃ α) (d : α×Bool → ℝ) (τ : ℝ)
    (hface : ∀ x, 2-τ ≤
      d (x,false)+d (e₁ x,true)+d (e₂ x,false)+d (x,true)) :
    (Fintype.card α : ℝ)*(2-τ)/2 ≤ ∑ b : α×Bool, d b := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hface x)
  rw [twice_face_incidence e₁ e₂ d, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at h
  linarith

theorem dense_one_displacement (e₁ e₂ : α ≃ α) [Nonempty α]
    (d : α×Bool → ℝ) (τ : ℝ)
    (hface : ∀ x, 2-τ ≤
      d (x,false)+d (e₁ x,true)+d (e₂ x,false)+d (x,true)) :
    ∃ b : α×Bool, (2-τ)/4 ≤ d b := by
  by_contra hn
  push Not at hn
  obtain ⟨x⟩ := ‹Nonempty α›
  linarith [hface x, hn (x,false), hn (e₁ x,true), hn (e₂ x,false), hn (x,true)]

/-- Each changed bond costs at most two.  Counting only genuinely
nonzero displacements does not overstate their number. -/
theorem distance_changed_count {β : Type*} [Fintype β]
    (d : β → ℝ) (hmax : ∀ b, d b ≤ 2) :
    (∑ b, d b) ≤ 2*(↑(Finset.univ.filter (fun b => d b ≠ 0)).card : ℝ) := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.filter (fun b => d b ≠ 0), d b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : d b = 0 <;> simp [h]
    _ ≤ ∑ _b ∈ Finset.univ.filter (fun b => d b ≠ 0), (2:ℝ) :=
      Finset.sum_le_sum fun b _ => hmax b
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem dense_changed_lower (e₁ e₂ : α ≃ α) (d : α×Bool → ℝ)
    (τ : ℝ) (hmax : ∀ b, d b ≤ 2)
    (hface : ∀ x, 2-τ ≤
      d (x,false)+d (e₁ x,true)+d (e₂ x,false)+d (x,true)) :
    (Fintype.card α : ℝ)*(2-τ)/4 ≤
      (↑(Finset.univ.filter (fun b => d b ≠ 0)).card : ℝ) := by
  have ht := dense_total_distance e₁ e₂ d τ hface
  have hc := distance_changed_count d hmax
  linarith

/-- Each dense face has at least one LARGE displacement.  Incidence
then forces half as many large bonds as there are coarse sites,
rather than only a lower bound on the number of nonzero bonds. -/
theorem dense_large_bonds (e₁ e₂ : α ≃ α) (d : α×Bool → ℝ) (τ : ℝ)
    (hface : ∀ x, 2-τ ≤
      d (x,false)+d (e₁ x,true)+d (e₂ x,false)+d (x,true)) :
    (Fintype.card α : ℝ)/2 ≤
      (↑(Finset.univ.filter (fun b => (2-τ)/4 ≤ d b)).card : ℝ) := by
  classical
  let large : α×Bool → ℝ := fun b => if (2-τ)/4 ≤ d b then 1 else 0
  have hL (x : α) : 2-(1:ℝ) ≤
      large (x,false)+large (e₁ x,true)+large (e₂ x,false)+large (x,true) := by
    have h₁ : 0 ≤ large (x,false) := by unfold large; split <;> norm_num
    have h₂ : 0 ≤ large (e₁ x,true) := by unfold large; split <;> norm_num
    have h₃ : 0 ≤ large (e₂ x,false) := by unfold large; split <;> norm_num
    have h₄ : 0 ≤ large (x,true) := by unfold large; split <;> norm_num
    by_cases a : (2-τ)/4 ≤ d (x,false)
    · have h : large (x,false)=1 := by simp [large,a]
      linarith
    by_cases b : (2-τ)/4 ≤ d (e₁ x,true)
    · have h : large (e₁ x,true)=1 := by simp [large,b]
      linarith
    by_cases c : (2-τ)/4 ≤ d (e₂ x,false)
    · have h : large (e₂ x,false)=1 := by simp [large,c]
      linarith
    by_cases e : (2-τ)/4 ≤ d (x,true)
    · have h : large (x,true)=1 := by simp [large,e]
      linarith
    push Not at a b c e
    linarith [hface x]
  have ht := dense_total_distance e₁ e₂ large 1 hL
  have hsum : (∑ b : α×Bool, large b) =
      (↑(Finset.univ.filter (fun b => (2-τ)/4 ≤ d b)).card : ℝ) := by
    unfold large
    rw [← Finset.sum_filter]
    simp
  rw [hsum] at ht
  linarith

theorem dense_likelihood_invoice (e₁ e₂ : α ≃ α) (d : α×Bool → ℝ)
    (τ βp : ℝ) (hβ : 0 ≤ βp)
    (hface : ∀ x, 2-τ ≤
      d (x,false)+d (e₁ x,true)+d (e₂ x,false)+d (x,true)) :
    βp*(Fintype.card α : ℝ)*(2-τ) ≤ 2*βp*(∑ b : α×Bool, d b) := by
  have h := mul_le_mul_of_nonneg_left (dense_total_distance e₁ e₂ d τ hface)
    (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hβ)
  linarith
end Torus

section Packing
/-- Cover a finite changed-bond set by sets with at most d0 bonds. -/
theorem cover_anchor_count {ι β : Type*} [DecidableEq β]
    (A : Finset ι) (D : ι → Finset β) (S : Finset β) (d0 : ℕ)
    (hS : S ⊆ A.biUnion D) (hD : ∀ i ∈ A, (D i).card ≤ d0) :
    S.card ≤ A.card*d0 := by
  calc
    _ ≤ (A.biUnion D).card := Finset.card_le_card hS
    _ ≤ ∑ i ∈ A, (D i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, d0 := Finset.sum_le_sum hD
    _ = _ := by simp [Finset.sum_const]

/-- Disjoint anchor balls, even across the periodic seam, cannot
contain more sites than their common universe. Their actual geometric
cardinality is supplied as v. -/
theorem packed_anchor_count {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset ι) (N : ι → Finset α) (v : ℕ)
    (hd : (↑A : Set ι).PairwiseDisjoint N)
    (hN : ∀ i ∈ A, v ≤ (N i).card) :
    A.card*v ≤ Fintype.card α := by
  calc
    _ = ∑ _i ∈ A, v := by simp [Finset.sum_const]
    _ ≤ ∑ i ∈ A, (N i).card := Finset.sum_le_sum hN
    _ = (A.biUnion N).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := Finset.card_le_univ _

/-- Actual periodic box cardinality, once the injective local
coordinates have been identified, is the fourth power of side length. -/
theorem four_box_card (s : ℕ) (I : Finset (Fin 4 → Fin s))
    (hI : I = Finset.univ) :
    I.card = s^4 := by rw [hI, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]

/-- Eliminate the anchor count and the volume from the two inequalities
to get the dense-deep spacing obstruction. -/
theorem dense_spacing_obstruction (N a v d0 τ : ℝ)
    (hN : 0 < N) (hv : 0 ≤ v) (hd : 0 ≤ d0) (hτ : τ < 2)
    (hchanged : N*(2-τ) ≤ 4*d0*a)
    (hpack : a*v ≤ N) :
    v ≤ 4*d0/(2-τ) := by
  have hh : N*(v*(2-τ)) ≤ N*(4*d0) := by
    calc
      _ = (N*(2-τ))*v := by ring
      _ ≤ (4*d0*a)*v := mul_le_mul_of_nonneg_right hchanged hv
      _ = (4*d0)*(a*v) := by ring
      _ ≤ (4*d0)*N := mul_le_mul_of_nonneg_left hpack (mul_nonneg (by norm_num) hd)
      _ = _ := by ring
  exact (le_div_iff₀ (by linarith : 0 < 2-τ)).2
    (le_of_mul_le_mul_left hh hN)
/-- Strengthened spacing obstruction for a hybrid decomposition:
weak moves cannot cover a face's necessary large edge, and every such
edge must belong to bounded deep exception sets. -/
theorem dense_large_spacing (N a v d0 : ℝ)
    (hN : 0 < N) (hv : 0 ≤ v) (hd : 0 ≤ d0)
    (hlarge : N ≤ 2*d0*a) (hpack : a*v ≤ N) :
    v ≤ 2*d0 := by
  have hh : N*v ≤ N*(2*d0) := by
    calc
      _ ≤ (2*d0*a)*v := mul_le_mul_of_nonneg_right hlarge hv
      _ = (2*d0)*(a*v) := by ring
      _ ≤ (2*d0)*N := mul_le_mul_of_nonneg_left hpack (mul_nonneg (by norm_num) hd)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hh hN

end Packing

section MatchingPartitions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matched vertex set is relabelled as pair index × endpoint sign.
Every block compatible with the matching consists of entire pairs. -/
def pairBlock (A : Finset ι) : Finset (ι×Bool) :=
  A.product Finset.univ

def pairCompress (B : Finset (ι×Bool)) : Finset ι :=
  B.image Prod.fst

omit [Fintype ι] [DecidableEq ι] in
theorem mem_pairBlock (A : Finset ι) (x : ι×Bool) :
    x ∈ pairBlock A ↔ x.1 ∈ A := by
  simp [pairBlock, Finset.mem_product]

omit [Fintype ι] in
theorem compress_pairBlock (A : Finset ι) :
    pairCompress (pairBlock A) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := Finset.mem_image.mp hx
    rw [← h]
    exact (mem_pairBlock A y).1 hy
  · intro hx
    exact Finset.mem_image.mpr ⟨(x,false),(mem_pairBlock A _).2 hx,rfl⟩

omit [Fintype ι] in
theorem pairBlock_injective : Function.Injective (pairBlock : Finset ι → Finset (ι×Bool)) := by
  intro A B h
  have hc := congrArg pairCompress h
  simpa only [compress_pairBlock] using hc

def partitionOK {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  P.biUnion id = Finset.univ

def liftPartition (P : Finset (Finset ι)) : Finset (Finset (ι×Bool)) :=
  P.image pairBlock

def compressPartition (Q : Finset (Finset (ι×Bool))) : Finset (Finset ι) :=
  Q.image pairCompress

def saturatedPartition (Q : Finset (Finset (ι×Bool))) : Prop :=
  ∀ B ∈ Q, pairBlock (pairCompress B) = B

omit [Fintype ι] in
theorem compress_lift_partition (P : Finset (Finset ι)) :
    compressPartition (liftPartition P) = P := by
  unfold compressPartition liftPartition
  rw [Finset.image_image]
  ext x
  simp only [Finset.mem_image, Function.comp_apply, compress_pairBlock]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨x,hx,rfl⟩

omit [Fintype ι] in
theorem lift_compress_partition (Q : Finset (Finset (ι×Bool)))
    (hs : saturatedPartition Q) :
    liftPartition (compressPartition Q) = Q := by
  unfold liftPartition compressPartition
  rw [Finset.image_image]
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,h⟩ := Finset.mem_image.mp hx
    change pairBlock (pairCompress y) = x at h
    rw [hs y hy] at h
    simpa [← h] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x,hx,hs x hx⟩

omit [Fintype ι] in
theorem lift_partition_card (P : Finset (Finset ι)) :
    (liftPartition P).card = P.card := by
  exact Finset.card_image_of_injective P pairBlock_injective

omit [Fintype ι] in
theorem lift_partition_saturated (P : Finset (Finset ι)) :
    saturatedPartition (liftPartition P) := by
  intro B hB
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hB
  rw [compress_pairBlock]

theorem partition_lift_ok (P : Finset (Finset ι)) (h : partitionOK P) :
    partitionOK (liftPartition P) := by
  rcases h with ⟨hne,hd,hcover⟩
  refine ⟨?_,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨x,hx⟩ := hne A hA
    exact ⟨(x,false),(mem_pairBlock A _).2 hx⟩
  · intro B hB C hC hneq
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have hn : A ≠ D := fun heq => hneq (congrArg pairBlock heq)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (hd A hA D hD hn)
      ((mem_pairBlock A x).1 hx) ((mem_pairBlock D x).1 hy)
  · apply Finset.eq_univ_of_forall
    intro x
    have hx : x.1 ∈ P.biUnion id := by rw [hcover]; simp
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨pairBlock A,Finset.mem_image.mpr ⟨A,hA,rfl⟩,(mem_pairBlock A x).2 ha⟩

theorem partition_compress_ok (Q : Finset (Finset (ι×Bool)))
    (h : partitionOK Q) (hs : saturatedPartition Q) :
    partitionOK (compressPartition Q) := by
  rcases h with ⟨hne,hd,hcover⟩
  refine ⟨?_,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨x,hx⟩ := hne A hA
    exact ⟨x.1,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  · intro B hB C hC hneq
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have hn : A ≠ D := fun heq => hneq (congrArg pairCompress heq)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxa : (x,false) ∈ A := by rw [← hs A hA]; exact (mem_pairBlock _ _).2 hx
    have hxd : (x,false) ∈ D := by rw [← hs D hD]; exact (mem_pairBlock _ _).2 hy
    exact Finset.disjoint_left.mp (hd A hA D hD hn) hxa hxd
  · apply Finset.eq_univ_of_forall
    intro x
    have hx : (x,false) ∈ Q.biUnion id := by rw [hcover]; simp
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨pairCompress A,Finset.mem_image.mpr ⟨A,hA,rfl⟩,
        Finset.mem_image.mpr ⟨(x,false),ha,rfl⟩⟩

omit [Fintype ι] in
theorem compress_partition_card (Q : Finset (Finset (ι×Bool)))
    (hs : saturatedPartition Q) : (compressPartition Q).card = Q.card := by
  have h := lift_partition_card (compressPartition Q)
  rw [lift_compress_partition Q hs] at h
  exact h.symm

/-- Exact bijection for a fixed global matching: partition its m
distinguishable pairs into k blocks, or partition its vertices into k
matching-compatible even blocks. Local matchings are recovered by
restricting the fixed global matching. No assumption about weights. -/
noncomputable def matching_partition_equiv (k : ℕ) :
    {P : Finset (Finset ι) // partitionOK P ∧ P.card=k} ≃
    {Q : Finset (Finset (ι×Bool)) //
      partitionOK Q ∧ Q.card=k ∧ saturatedPartition Q} where
  toFun P := ⟨liftPartition P.1, partition_lift_ok P.1 P.2.1,
    (lift_partition_card P.1).trans P.2.2, lift_partition_saturated P.1⟩
  invFun Q := ⟨compressPartition Q.1,
    partition_compress_ok Q.1 Q.2.1 Q.2.2.2,
    (compress_partition_card Q.1 Q.2.2.2).trans Q.2.2.1⟩
  left_inv P := Subtype.ext (compress_lift_partition P.1)
  right_inv Q := Subtype.ext (lift_compress_partition Q.1 Q.2.2.2)

/-- The compatible-fragmentation count is exactly the combinatorial
partition count S(m,k). Here it is expressed as the cardinality of
actual set partitions, not merely assumed from the Stirling recurrence. -/
theorem fixed_matching_partition_count (k : ℕ) :
    Nat.card {Q : Finset (Finset (ι×Bool)) //
      partitionOK Q ∧ Q.card=k ∧ saturatedPartition Q} =
    Nat.card {P : Finset (Finset ι) // partitionOK P ∧ P.card=k} :=
  Nat.card_congr (matching_partition_equiv (ι:=ι) k).symm

/-- Hence no partition count can exceed the number of pair indices in
its number of nonempty blocks. -/
theorem partition_block_card (P : Finset (Finset ι)) (h : partitionOK P) :
    P.card ≤ Fintype.card ι := by
  have hdis : (↑P : Set (Finset ι)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact h.2.1 A hA B hB hne
  calc
    _ = ∑ _i ∈ P, (1:ℕ) := by simp
    _ ≤ ∑ A ∈ P, A.card := Finset.sum_le_sum fun A hA =>
      Finset.card_pos.mpr (h.1 A hA)
    _ = (P.biUnion id).card := (Finset.card_biUnion hdis).symm
    _ = _ := by rw [h.2.2, Finset.card_univ]

/-- Group actual pair partitions by their number of blocks. The
multiplicity is the finite set-partition count appearing in H_m. -/
theorem partition_factorial_group (S : Finset (Finset (Finset ι)))
    (hS : ∀ P ∈ S, partitionOK P) :
    (∑ P ∈ S, ((P.card-1).factorial : ℝ)) =
      ∑ k ∈ Finset.range (Fintype.card ι+1),
        (↑(S.filter (fun P => P.card=k)).card : ℝ) * (k-1).factorial := by
  have hm : ∀ P ∈ S, P.card ∈ Finset.range (Fintype.card ι+1) := by
    intro P hP
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (partition_block_card P (hS P hP)))
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun P => ((P.card-1).factorial : ℝ))]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = ∑ _P ∈ S.filter (fun P => P.card=k), ((k-1).factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [(Finset.mem_filter.mp hP).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact factorial coefficient from the ordered nonempty blocks in a
logarithm expansion: k! choices of order and factor 1/k. -/
theorem log_partition_factor (k : ℕ) (hk : 0 < k) :
    (k.factorial : ℝ)/(k:ℝ) = ((k-1).factorial : ℝ) := by
  cases k with
  | zero => simp at hk
  | succ n =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp [mul_comm, Nat.cast_add, Nat.cast_one, show (n:ℝ)+1 ≠ 0 by positivity]

/-- Each finite matching weight times all its compatible pair
partitions can be summed exactly. This is the positive upper envelope
used after exterior signs are bounded, not an assertion of their
factorization or positivity. -/
theorem matching_partition_envelope {β : Type*}
    (M : Finset β) (S : Finset (Finset (Finset ι))) (hS : ∀ P ∈ S, partitionOK P)
    (w : β → ℝ) (a : β → Finset (Finset ι) → ℂ)
    (_hw : ∀ m ∈ M, 0 ≤ w m)
    (ha : ∀ m ∈ M, ∀ P ∈ S, ‖a m P‖ ≤ w m*((P.card-1).factorial : ℝ)) :
    ‖∑ m ∈ M, ∑ P ∈ S, a m P‖ ≤
      (∑ m ∈ M, w m) *
      (∑ k ∈ Finset.range (Fintype.card ι+1),
        (↑(S.filter (fun P => P.card=k)).card : ℝ) * (k-1).factorial) := by
  calc
    _ ≤ ∑ m ∈ M, ‖∑ P ∈ S, a m P‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ M, ∑ P ∈ S, w m*((P.card-1).factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => ha m hm P hP)
    _ = _ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, partition_factorial_group S hS]

/-- Product of geometric pair envelopes. Distances sum over matched
pairs; this does NOT bound a spanning-tree distance between the pairs. -/
theorem matching_distance_product {β : Type*} (M : Finset β)
    (A μ : ℝ) (d : β → ℝ) :
    (∏ e ∈ M, A*Real.exp (-μ*d e)) =
      A^M.card*Real.exp (-μ*∑ e ∈ M, d e) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]

#print axioms partition_factorial_group
#print axioms log_partition_factor
#print axioms matching_partition_envelope
#print axioms matching_distance_product

#print axioms compress_pairBlock
#print axioms pairBlock_injective
#print axioms compress_lift_partition
#print axioms lift_compress_partition
#print axioms lift_partition_card
#print axioms lift_partition_saturated
#print axioms partition_lift_ok
#print axioms partition_compress_ok
#print axioms compress_partition_card
#print axioms matching_partition_equiv
#print axioms fixed_matching_partition_count
#print axioms partition_block_card
end MatchingPartitions

#print axioms quaternion_commutator
#print axioms two_factor_telescope
#print axioms plaquette_telescope
#print axioms dense_face_deficit
#print axioms twice_face_incidence
#print axioms dense_total_distance
#print axioms dense_one_displacement
#print axioms distance_changed_count
#print axioms dense_changed_lower
#print axioms dense_large_bonds
#print axioms dense_likelihood_invoice
#print axioms cover_anchor_count
#print axioms packed_anchor_count
#print axioms four_box_card
#print axioms dense_spacing_obstruction
#print axioms dense_large_spacing
end DenseRoughScope
