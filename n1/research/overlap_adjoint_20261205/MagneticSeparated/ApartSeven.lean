import LocalStencil

/-!
# The count of site and color lines within a torus buffer
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open XuGap.ActualFiniteSU2OverlapU01 (coord)

abbrev offsetBox (R : ℕ) := ↥(Finset.Icc (-(R:ℤ)) R)

theorem offset_count (R : ℕ) : Fintype.card (offsetBox R) = 2*R+1 := by
  unfold offsetBox
  rw [Fintype.card_coe,Int.card_Icc]
  omega

variable [NeZero n] {R : ℕ}

def offsetSite (x : Site n) (a : Fin 4 → offsetBox R) : Site n :=
  (x.1 + ((a 0).val : Fin n), x.2.1 + ((a 1).val : Fin n),
   x.2.2.1 + ((a 2).val : Fin n), x.2.2.2 + ((a 3).val : Fin n))

def nearLines (R : ℕ) (x : Site n) : Finset (RootColor n) :=
  univ.image (fun z : (Fin 4 → offsetBox R) × Fin 3 => (offsetSite x z.1,z.2))

theorem near_count (R : ℕ) (x : Site n) :
    (nearLines R x).card ≤ (2*R+1)^4 * 3 := by
  refine card_image_le.trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,offset_count,Fintype.card_fin,Fintype.card_fin]

theorem distance_offset {x y : Site n} (h : reaches ((R:ℝ)/n) x y) (i : Fin 4) :
    ∃ a : offsetBox R, coord y i = coord x i + (a.val : Fin n) := by
  obtain ⟨z,d⟩ := h
  have e := (dist_pi_le_iff (by positivity : 0 ≤ (R:ℝ)/n)).mp d i
  rw [Real.dist_eq,shiftedPoint,unit_entry_coord,unit_entry_coord] at e
  let a : ℤ := (coord y i).val + z i * (n:ℤ) - (coord x i).val
  have b : |(a:ℝ)| ≤ (R:ℝ) := by
    have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [show (↑(coord y i).val:ℝ)/n + z i - (coord x i).val/(n:ℝ) = (a:ℝ)/n by
      unfold a; push_cast; field_simp,
      abs_div,abs_of_pos p] at e
    exact (div_le_div_iff_of_pos_right p).mp e
  have f : |a| ≤ (R:ℤ) := by exact_mod_cast b
  refine ⟨⟨a,mem_Icc.mpr (abs_le.mp f)⟩,?_⟩
  change coord y i = coord x i + (a:Fin n)
  simp [a]

theorem near_member {x : Site n} {j : RootColor n} (h : reaches ((R:ℝ)/n) x j.1) :
    j ∈ nearLines R x := by
  choose a eq using distance_offset h
  refine mem_image.mpr ⟨(a,j.2),mem_univ _,?_⟩
  refine Prod.ext ?_ rfl
  exact Prod.ext (eq 0).symm (Prod.ext (eq 1).symm (Prod.ext (eq 2).symm (eq 3).symm))

def barred (R : ℕ) (f : Fin k → RootColor n) :=
  univ.biUnion fun i => nearLines R (f i).1

theorem barred_count {R : ℕ} (f : Fin k → RootColor n) (p : k ≤ 6) :
    (barred R f).card ≤ 18*(2*R+1)^4 := by
  refine (card_biUnion_le_card_mul univ (fun i => nearLines R (f i).1)
    ((2*R+1)^4*3) (fun _ _ => near_count _ _)).trans ?_
  rw [card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ p).trans_eq (by ring)

theorem not_barred {f : Fin k → RootColor n} {i : RootColor n} (h : i ∉ barred R f) (j : Fin k) :
    ¬reaches ((R:ℝ)/n) (f j).1 i.1 :=
  fun e => h (mem_biUnion.mpr ⟨j,mem_univ _,near_member e⟩)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.offset_count
#print axioms XuGap.MagneticGrid.Centered.near_count
#print axioms XuGap.MagneticGrid.Centered.distance_offset
#print axioms XuGap.MagneticGrid.Centered.near_member
#print axioms XuGap.MagneticGrid.Centered.barred_count
#print axioms XuGap.MagneticGrid.Centered.not_barred

/-!
# A large original pair while avoiding six neighborhoods at either end
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

variable [NeZero n] {R : ℕ} {M C δ : ℝ}

def fitsSeven (n R : ℕ) (C δ : ℝ) : Prop :=
  216 * (2*(R:ℝ)+1)^4 * C ≤ (n:ℝ)^4 * δ

omit [NeZero n] in
theorem color_lines (n : ℕ) : (Fintype.card (RootColor n):ℝ) = 3*(n:ℝ)^4 := by
  simp [RootColor,Site,Fintype.card_prod]
  ring

omit [NeZero n] in
theorem sum_forbidden (T : Finset (RootColor n)) (s : ℝ) :
    (∑ i : RootColor n, ∑ _j : RootColor n, if i ∈ T then s else 0) =
      3*(n:ℝ)^4 * (T.card*s) := by
  rw [sum_comm]
  simp only [Finset.sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,color_lines]

theorem forbidden_le (T : Finset (RootColor n)) (f : fitsSeven n R C δ)
    (s : T.card ≤ 18*(2*R+1)^4) (a : 0 ≤ M) (c : 0 ≤ C) :
    (∑ i : RootColor n, ∑ _j : RootColor n,
      if i ∈ T then M * ((n:ℝ)⁻¹^8 * C) else 0) ≤ M*δ/4 := by
  rw [sum_forbidden]
  have p : (T.card:ℝ) ≤ 18*(2*(R:ℝ)+1)^4 := by exact_mod_cast s
  have q : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have e : 12 * (T.card:ℝ) * C ≤ (n:ℝ)^4 * δ := by
    unfold fitsSeven at f
    linarith only [f,mul_le_mul_of_nonneg_right p c]
  have t := mul_le_mul_of_nonneg_left e a
  refine le_trans (b:=M * (12 * (T.card:ℝ)*C) / (4*(n:ℝ)^4)) (le_of_eq (by field_simp; ring)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [t]

theorem large_avoiding (f g : Site n → ℝ) (A : RootColor n → RootColor n → ℝ)
    (p : 0 < δ) (u : 0 ≤ M) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (positive : ∀ i j, 0 ≤ A i j) (total : (∑ i, ∑ j, A i j) = M*2)
    (high : M * (4*δ) < ∑ i, ∑ j, f i.1 * g j.1 * A i j)
    (c : 0 ≤ C) (small : fitsSeven n R C δ)
    (cap : ∀ i j, A i j ≤ M * ((n:ℝ)⁻¹^8 * C))
    (I J : Finset (RootColor n)) (a : I.card ≤ 18*(2*R+1)^4) (b : J.card ≤ 18*(2*R+1)^4) :
    ∃ i j, i ∉ I ∧ j ∉ J ∧ δ ≤ f i.1 ∧ δ ≤ g j.1 ∧ M * ((n:ℝ)⁻¹^8 * (δ/7)) < A i j := by
  by_contra! e
  let z := M * ((n:ℝ)⁻¹^8 * (δ/7))
  let s := M * ((n:ℝ)⁻¹^8 * C)
  have hz : 0 ≤ z := by unfold z; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have h (i j) : f i.1 * g j.1 * A i j ≤ δ * A i j + z +
      (if i ∈ I then s else 0) + (if j ∈ J then s else 0) := by
    have w := positive i j
    have v : f i.1 * g j.1 * A i j ≤ A i j := mul_le_of_le_one_left w (mul_le_one₀ (hf _).2 (hg _).1 (hg _).2)
    by_cases x : i ∈ I
    · rw [if_pos x]
      refine (v.trans (cap _ _)).trans ?_
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    by_cases y : j ∈ J
    · rw [if_neg x,if_pos y,add_zero]
      exact (v.trans (cap _ _)).trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg x,if_neg y,add_zero,add_zero]
    rcases le_or_gt δ (f i.1) with r | r
    · rcases le_or_gt δ (g j.1) with t | t
      · exact (v.trans (e i j x y r t)).trans (le_add_of_nonneg_left (mul_nonneg p.le w))
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hg _).1 (hf _).2).trans
        t.le) w).trans (le_add_of_nonneg_right hz)
    exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (hf _).1 (hg _).2).trans
      r.le) w).trans (le_add_of_nonneg_right hz)
  have i₀ := forbidden_le I small a u c
  have j₀ := forbidden_le J small b u c
  rw [sum_comm] at j₀
  have zz : (∑ _i : RootColor n, ∑ _j : RootColor n, z) = 9*M*δ/7 := by
    have k : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp only [z,sum_const,nsmul_eq_mul,card_univ,color_lines]
    field_simp
    ring
  have r := high.trans_le (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)
  simp only [sum_add_distrib,←Finset.mul_sum,total,zz] at r
  unfold s at r
  linarith only [r,i₀,j₀,mul_nonneg u p.le]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.color_lines
#print axioms XuGap.MagneticGrid.Centered.sum_forbidden
#print axioms XuGap.MagneticGrid.Centered.forbidden_le
#print axioms XuGap.MagneticGrid.Centered.large_avoiding

/-!
# Greedy selection of seven uniformly separated representatives on each side
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

variable {R : ℕ} {M C δ : ℝ}

def mutuallyFar (R : ℕ) (x : Fin k → RootColor n) :=
  ∀ i j, i ≠ j → ¬reaches ((R:ℝ)/n) (x i).1 (x j).1

theorem mutuallyFar.adjoin [NeZero n] {x : Fin k → RootColor n} (h : mutuallyFar R x)
    {z : RootColor n} (a : z ∉ barred R x) :
    mutuallyFar R (Fin.cons z x) := by
  intro i j e
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => contradiction
    | succ j =>
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact fun p => not_barred a j p.symm
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact not_barred a i
    | succ j =>
      simp only [Fin.cons_succ]
      exact h i j (fun p => e (congrArg Fin.succ p))

theorem choose_seven [NeZero n] (f g : Site n → ℝ) (A : RootColor n → RootColor n → ℝ)
    (p : 0 < δ) (u : 0 ≤ M) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (positive : ∀ i j, 0 ≤ A i j) (total : (∑ i, ∑ j, A i j) = M*2)
    (high : M * (4*δ) < ∑ i, ∑ j, f i.1 * g j.1 * A i j)
    (c : 0 ≤ C) (small : fitsSeven n R C δ)
    (cap : ∀ i j, A i j ≤ M * ((n:ℝ)⁻¹^8 * C)) (l : ℕ) (hl : l ≤ 7) :
    ∃ i j : Fin l → RootColor n, mutuallyFar R i ∧ mutuallyFar R j ∧
      ∀ r, δ ≤ f (i r).1 ∧ δ ≤ g (j r).1 ∧ M * ((n:ℝ)⁻¹^8 * (δ/7)) < A (i r) (j r) := by
  induction l with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun z => Fin.elim0 z,fun z => Fin.elim0 z,fun z => Fin.elim0 z⟩
  | succ l ih =>
    obtain ⟨i,j,a,b,d⟩ := ih (by omega)
    obtain ⟨x,y,aa,bb,s⟩ := large_avoiding f g A p u hf hg positive total high c small cap
      (barred R i) (barred R j) (barred_count i (by omega)) (barred_count j (by omega))
    refine ⟨_,_,a.adjoin aa,b.adjoin bb,?_⟩
    intro t
    cases t using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using s
    | succ k => simpa only [Fin.cons_succ] using d k

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.mutuallyFar.adjoin
#print axioms XuGap.MagneticGrid.Centered.choose_seven
