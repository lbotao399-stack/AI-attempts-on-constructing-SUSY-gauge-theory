import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Powerset

/-!
# All ordered source coordinates from the canonical anticommutators
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def ket (Y : ι → H →ₗ[ℂ] H) (Ω : H) : List ι → H
  | [] => Ω
  | i::l => Y i (ket Y Ω l)

def exterior (Y : ι → H →ₗ[ℂ] H) :=
  ∀ i j v, Y i (Y j v) + Y j (Y i v) = 0

theorem duplicate {Y : ι → H →ₗ[ℂ] H} (e : exterior Y) (Ω : H)
    (l : List ι) {i : ι} (h : i ∈ l) : Y i (ket Y Ω l) = 0 := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [ket]
    rcases List.mem_cons.mp h with rfl|a
    · have t := e i i (ket Y Ω l)
      rw [←two_smul ℂ,smul_eq_zero] at t
      exact t.resolve_left (by norm_num)
    have t := e i j (ket Y Ω l)
    rwa [ih a,map_zero,add_zero] at t

theorem repeated {Y : ι → H →ₗ[ℂ] H} (e : exterior Y) (Ω : H)
    (l : List ι) (h : ¬l.Nodup) : ket Y Ω l = 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [ket]
    by_cases hi : i ∈ l
    · exact duplicate e Ω l hi
    rw [ih (fun a => h (List.nodup_cons.mpr ⟨hi,a⟩)),map_zero]

variable [DecidableEq ι]

structure Frame (ι H : Type) [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Ω : H
  X : ι → H →ₗ[ℂ] H
  Y : ι → H →ₗ[ℂ] H
  unit : ‖Ω‖ = 1
  empty : ∀ i, X i Ω = 0
  adj : ∀ i u v, ⟪Y i u,v⟫_ℂ = ⟪u,X i v⟫_ℂ
  anti : exterior Y
  car : ∀ i j v, X i (Y j v) + Y j (X i v) = if i = j then v else 0

variable (F : Frame ι H)

theorem Frame.absent (F : Frame ι H) (l : List ι) {i : ι} (a : i ∉ l) :
    F.X i (ket F.Y F.Ω l) = 0 := by
  induction l with
  | nil => exact F.empty i
  | cons j l ih =>
    have h := F.car i j (ket F.Y F.Ω l)
    simp only [List.mem_cons,not_or] at a
    rw [ih a.2,map_zero,add_zero,if_neg a.1] at h
    exact h

theorem Frame.diagonal (l : List ι) (h : l.Nodup) :
    ⟪ket F.Y F.Ω l,ket F.Y F.Ω l⟫_ℂ = 1 := by
  induction l with
  | nil => simp [ket,inner_self_eq_norm_sq_to_K,F.unit]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have c := F.car i i (ket F.Y F.Ω l)
    rw [F.absent l a,map_zero,add_zero,if_pos rfl] at c
    rw [ket,F.adj,c,ih b]

theorem Frame.off (l r : List ι) {i : ι} (p : i ∈ l) (q : i ∉ r) :
    ⟪ket F.Y F.Ω l,ket F.Y F.Ω r⟫_ℂ = 0 := by
  have h := F.car i i (ket F.Y F.Ω l)
  rw [duplicate F.anti _ _ p,map_zero,zero_add,if_pos rfl] at h
  rw [← h,F.adj,F.absent r q,inner_zero_right]

def Frame.column (F : Frame ι H) (s : Finset ι) := ket F.Y F.Ω s.toList

theorem Frame.orth (F : Frame ι H) : Orthonormal ℂ F.column := by
  apply orthonormal_iff_ite.mpr
  intro s t
  split_ifs with h
  · subst t
    exact F.diagonal _ s.nodup_toList
  by_cases e : ∃ i ∈ s, i ∉ t
  · obtain ⟨i,a,b⟩ := e
    exact F.off _ _ (mem_toList.mpr a) (mt mem_toList.mp b)
  have d : ∃ i ∈ t, i ∉ s := by
    by_contra g
    push_neg at e g
    exact h (Finset.ext fun i => ⟨e i,g i⟩)
  obtain ⟨i,a,b⟩ := d
  exact inner_eq_zero_symm.mp (F.off _ _ (mem_toList.mpr a) (mt mem_toList.mp b))

variable [Fintype ι]

def Frame.basis (F : Frame ι H) (size : finrank ℂ H = 2^Fintype.card ι) :
    OrthonormalBasis (Finset ι) ℂ H :=
  OrthonormalBasis.mk F.orth
    (F.orth.linearIndependent.span_eq_top_of_card_eq_finrank
      (Fintype.card_finset.trans size.symm)).ge

theorem Frame.basis_apply (F : Frame ι H) (size : finrank ℂ H = 2^Fintype.card ι) (s : Finset ι) :
    F.basis size s = ket F.Y F.Ω s.toList := by
  rw [basis,OrthonormalBasis.coe_mk]
  rfl

theorem Frame.resolution (F : Frame ι H) (size : finrank ℂ H = 2^Fintype.card ι) (v : H) :
    ∑ s : Finset ι, ⟪ket F.Y F.Ω s.toList,v⟫_ℂ • ket F.Y F.Ω s.toList = v := by
  simpa only [F.basis_apply] using (F.basis size).sum_repr' v

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.duplicate
#print axioms XuGap.MagneticGrid.Centered.repeated
#print axioms XuGap.MagneticGrid.Centered.Frame.absent
#print axioms XuGap.MagneticGrid.Centered.Frame.diagonal
#print axioms XuGap.MagneticGrid.Centered.Frame.off
#print axioms XuGap.MagneticGrid.Centered.Frame.orth
#print axioms XuGap.MagneticGrid.Centered.Frame.basis_apply
#print axioms XuGap.MagneticGrid.Centered.Frame.resolution

/-!
# Antisymmetry and transport in the original, possibly repeated, word order
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem two_orders {Y : ι → H →ₗ[ℂ] H} {Z : ι → K →ₗ[ℂ] K}
    (a : exterior Y) (b : exterior Z) (r : H) (s : K)
    {l t : List ι} (e : l.Perm t) :
    ∃ c : ℂ, ket Y r t = c • ket Y r l ∧ ket Z s t = c • ket Z s l := by
  induction e with
  | nil => exact ⟨1,(one_smul _ _).symm,(one_smul _ _).symm⟩
  | cons i _ ih =>
    obtain ⟨c,p,q⟩ := ih
    exact ⟨c,by rw [ket,p,map_smul,ket],by rw [ket,q,map_smul,ket]⟩
  | swap i j l =>
    refine ⟨-1,?_,?_⟩
    · rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left (a i j _)
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (b i j _)
  | trans _ _ x y =>
    obtain ⟨c,p,q⟩ := x
    obtain ⟨d,u,v⟩ := y
    exact ⟨d*c,by rw [u,p,smul_smul],by rw [v,q,smul_smul]⟩

variable [DecidableEq ι] [Fintype ι]
variable (F : Frame ι H) (size : finrank ℂ H = 2^Fintype.card ι)

def Frame.extend (F : Frame ι H) (size : finrank ℂ H = 2^Fintype.card ι)
    (Z : ι → K →ₗ[ℂ] K) (s : K) : H →ₗ[ℂ] K :=
  (F.basis size).toBasis.constr ℂ (fun t => ket Z s t.toList)

theorem Frame.extend_word (Z : ι → K →ₗ[ℂ] K) (a : exterior Z) (s : K) (l : List ι) :
    F.extend size Z s (ket F.Y F.Ω l) = ket Z s l := by
  by_cases h : l.Nodup
  · obtain ⟨c,p,q⟩ := two_orders F.anti a F.Ω s (List.toFinset_toList h)
    rw [p,q,map_smul,← F.basis_apply size]
    have u := Basis.constr_basis (F.basis size).toBasis ℂ (fun t => ket Z s t.toList) l.toFinset
    rw [OrthonormalBasis.coe_toBasis] at u
    exact congrArg (c • ·) u
  rw [repeated F.anti _ _ h,repeated a _ _ h,map_zero]

include size in
theorem Frame.ext_word (L M : H →ₗ[ℂ] K)
    (h : ∀ l, L (ket F.Y F.Ω l) = M (ket F.Y F.Ω l)) : L = M := by
  apply (F.basis size).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis,F.basis_apply]
  exact h _

include size in
theorem Frame.ext_read (u v : H)
    (h : ∀ l, ⟪ket F.Y F.Ω l,u⟫_ℂ = ⟪ket F.Y F.Ω l,v⟫_ℂ) : u = v := by
  exact (F.resolution size u).symm.trans (by simp only [h,F.resolution size v])

theorem Frame.extend_letter (Z : ι → K →ₗ[ℂ] K) (a : exterior Z) (s : K) (i : ι) (v : H) :
    F.extend size Z s (F.Y i v) = Z i (F.extend size Z s v) := by
  have e : (F.extend size Z s).comp (F.Y i) = (Z i).comp (F.extend size Z s) := by
    apply F.ext_word size
    intro l
    rw [LinearMap.comp_apply,LinearMap.comp_apply,←ket,F.extend_word size Z a,
      F.extend_word size Z a,ket]
  exact LinearMap.congr_fun e v

omit [Fintype ι] in
theorem Frame.adjoint_word (i : ι) (x y : H) :
    ⟪F.X i x,y⟫_ℂ = ⟪x,F.Y i y⟫_ℂ := by
  rw [← inner_conj_symm,←F.adj,inner_conj_symm]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.two_orders
#print axioms XuGap.MagneticGrid.Centered.Frame.extend_word
#print axioms XuGap.MagneticGrid.Centered.Frame.ext_word
#print axioms XuGap.MagneticGrid.Centered.Frame.ext_read
#print axioms XuGap.MagneticGrid.Centered.Frame.extend_letter
#print axioms XuGap.MagneticGrid.Centered.Frame.adjoint_word

/-!
# Rectangular centered substitution without a rank or coisometry assumption
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [Fintype ι]

def row (A : ι → H →ₗ[ℂ] H) (s : ι → ℂ) := ∑ i, s i • A i

theorem row_eval (A : ι → H →ₗ[ℂ] H) (s : ι → ℂ) (v : H) :
    row A s v = ∑ i, s i • A i v := by
  rw [row,LinearMap.sum_apply]
  rfl

theorem rows_anti {A : ι → H →ₗ[ℂ] H} (p : exterior A) (S : Matrix κ ι ℂ) :
    exterior (fun j => row A (S j)) := by
  intro j k v
  simp only [row_eval,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm (f:=fun l i => (S k l*S j i) • A i (A l v)),← sum_add_distrib]
  refine sum_eq_zero fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_comm (S k i),← smul_add,p l i v,smul_zero]

variable [DecidableEq ι] (F : Frame ι H)

theorem Frame.row_adj (s : ι → ℂ) (u v : H) :
    ⟪row F.Y (star s) u,v⟫_ℂ = ⟪u,row F.X s v⟫_ℂ := by
  simp only [row_eval,sum_inner,inner_sum,inner_smul_left,inner_smul_right,F.adj,Pi.star_apply,
    starRingEnd_apply,star_star]

theorem Frame.row_car (s : ι → ℂ) (i : ι) (v : H) :
    F.X i (row F.Y s v) + row F.Y s (F.X i v) = s i • v := by
  simp only [row_eval,map_sum,map_smul,←sum_add_distrib,←smul_add,F.car]
  rw [sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ h
    rw [if_neg (Ne.symm h),smul_zero]
  simp

variable [DecidableEq κ] [Fintype κ]
variable (G : Frame κ K) (size : finrank ℂ K = 2^Fintype.card κ)
variable (S : Matrix κ ι ℂ)

def pull (F : Frame ι H) (G : Frame κ K) (size : finrank ℂ K = 2^Fintype.card κ)
    (S : Matrix κ ι ℂ) : K →ₗ[ℂ] H :=
  G.extend size (fun j => row F.Y (star (S j))) F.Ω

theorem pull_word (l : List κ) :
    pull F G size S (ket G.Y G.Ω l) =
      ket (fun j => row F.Y (star (S j))) F.Ω l :=
  G.extend_word size _ (rows_anti F.anti (fun j => star (S j))) _ l

theorem pull_omega : pull F G size S G.Ω = F.Ω := pull_word F G size S []

theorem pull_Y (j : κ) (v : K) :
    pull F G size S (G.Y j v) = row F.Y (star (S j)) (pull F G size S v) :=
  G.extend_letter size _ (rows_anti F.anti (fun j => star (S j))) _ j v

theorem pull_rows (s : κ → ℂ) (v : K) :
    pull F G size S (row G.Y (star s) v) =
      row F.Y (star (fun i => ∑ j, s j * S j i)) (pull F G size S v) := by
  simp only [row_eval,map_sum,map_smul,pull_Y,Pi.star_apply,star_sum,star_mul',sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

theorem pull_X (i : ι) (v : K) :
    F.X i (pull F G size S v) =
      pull F G size S (row G.X (fun j => star (S j i)) v) := by
  suffices e : (F.X i).comp (pull F G size S) =
      (pull F G size S).comp (row G.X (fun j => star (S j i))) from LinearMap.congr_fun e v
  apply G.ext_word size
  intro l
  simp only [LinearMap.comp_apply]
  induction l with
  | nil =>
    simp only [ket,pull_omega,F.empty,row_eval,G.empty,smul_zero,sum_const_zero,map_zero]
  | cons j l ih =>
    let z := ket G.Y G.Ω l
    have h : row G.X (fun k => star (S k i)) (G.Y j z) =
        star (S j i) • z - G.Y j (row G.X (fun k => star (S k i)) z) := by
      apply eq_sub_of_add_eq
      simp only [row_eval,map_sum,map_smul,←sum_add_distrib,←smul_add,G.car]
      rw [sum_eq_single j]
      · rw [if_pos rfl]
      · intro k _ hk
        rw [if_neg hk,smul_zero]
      simp
    rw [ket,h,map_sub,map_smul,pull_Y,pull_Y,←ih,eq_sub_iff_add_eq]
    exact F.row_car _ _ _

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

def block (F : Frame ι H) (G : Frame κ K) (size : finrank ℂ K = 2^Fintype.card κ)
    (S : Matrix κ ι ℂ) : H →ₗ[ℂ] K := LinearMap.adjoint (pull F G size S)

theorem block_read (u : K) (v : H) :
    ⟪u,block F G size S v⟫_ℂ = ⟪pull F G size S u,v⟫_ℂ :=
  LinearMap.adjoint_inner_right _ _ _

theorem block_empty (v : H) :
    ⟪G.Ω,block F G size S v⟫_ℂ = ⟪F.Ω,v⟫_ℂ := by
  rw [block_read,pull_omega]

theorem block_X (j : κ) (v : H) :
    G.X j (block F G size S v) = block F G size S (row F.X (S j) v) := by
  apply ext_inner_left ℂ
  intro w
  rw [← G.adj,block_read,block_read,pull_Y,F.row_adj]

theorem block_Y (i : ι) (v : H) :
    block F G size S (F.Y i v) =
      row G.Y (fun j => S j i) (block F G size S v) := by
  apply ext_inner_left ℂ
  intro w
  rw [block_read,← F.adjoint_word,pull_X,←block_read]
  simp only [row_eval,sum_inner,inner_sum,inner_smul_left,inner_smul_right,G.adjoint_word,
    starRingEnd_apply,star_star]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.row_eval
#print axioms XuGap.MagneticGrid.Centered.rows_anti
#print axioms XuGap.MagneticGrid.Centered.Frame.row_adj
#print axioms XuGap.MagneticGrid.Centered.Frame.row_car
#print axioms XuGap.MagneticGrid.Centered.pull_word
#print axioms XuGap.MagneticGrid.Centered.pull_omega
#print axioms XuGap.MagneticGrid.Centered.pull_Y
#print axioms XuGap.MagneticGrid.Centered.pull_rows
#print axioms XuGap.MagneticGrid.Centered.pull_X
#print axioms XuGap.MagneticGrid.Centered.block_read
#print axioms XuGap.MagneticGrid.Centered.block_empty
#print axioms XuGap.MagneticGrid.Centered.block_X
#print axioms XuGap.MagneticGrid.Centered.block_Y

/-!
# Composition on the full Fock space and the reversed map
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (F : Frame ι H) (G : Frame κ K) (P : Frame τ V)
    (si : finrank ℂ H = 2^Fintype.card ι) (sk : finrank ℂ K = 2^Fintype.card κ)
    (st : finrank ℂ V = 2^Fintype.card τ)
    (S : Matrix κ ι ℂ) (T : Matrix τ κ ℂ)

theorem pull_product (v : V) :
    pull F G sk S (pull G P st T v) = pull F P st (T*S) v := by
  suffices h : (pull F G sk S).comp (pull G P st T) = pull F P st (T*S)
    from LinearMap.congr_fun h v
  apply P.ext_word st
  intro l
  rw [LinearMap.comp_apply]
  induction l with
  | nil => rw [ket,pull_omega,pull_omega,pull_omega]
  | cons j l ih =>
    rw [ket,pull_Y,pull_Y,pull_rows,ih]
    rfl

theorem pull_id (v : H) : pull F F si 1 v = v := by
  suffices h : pull F F si 1 = LinearMap.id from LinearMap.congr_fun h v
  apply F.ext_word si
  intro l
  rw [LinearMap.id_apply]
  induction l with
  | nil => exact pull_omega F F si _
  | cons i l ih =>
    rw [ket,pull_Y,ih,row_eval]
    simp [Matrix.one_apply]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

theorem block_product (v : H) :
    block G P st T (block F G sk S v) = block F P st (T*S) v := by
  apply ext_inner_left ℂ
  intro w
  rw [block_read,block_read,block_read,pull_product]

theorem block_id (v : H) : block F F si 1 v = v := by
  apply ext_inner_left ℂ
  intro w
  rw [block_read,pull_id]

theorem block_omega : block F G sk S F.Ω = G.Ω := by
  apply G.ext_read sk
  rintro (_|⟨j,l⟩)
  · rw [ket,block_empty,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,G.unit,F.unit]
  rw [ket,G.adj,block_X,row_eval]
  simp only [F.empty,smul_zero,sum_const_zero,map_zero,G.adj,G.empty]

include si in
theorem block_reverse (v : H) :
    block F G sk S v = pull G F si S.conjTranspose v := by
  suffices h : block F G sk S = pull G F si S.conjTranspose from LinearMap.congr_fun h v
  apply F.ext_word si
  intro l
  induction l with
  | nil => rw [ket,block_omega,pull_omega]
  | cons i l ih =>
    rw [ket,block_Y,pull_Y,ih]
    congr 2
    funext j
    rw [Pi.star_apply,Matrix.conjTranspose_apply,star_star]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.pull_product
#print axioms XuGap.MagneticGrid.Centered.pull_id
#print axioms XuGap.MagneticGrid.Centered.block_product
#print axioms XuGap.MagneticGrid.Centered.block_id
#print axioms XuGap.MagneticGrid.Centered.block_omega
#print axioms XuGap.MagneticGrid.Centered.block_reverse

/-!
# Exact action on centered degrees and the Gram operator of a block
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (F : Frame ι H) (G : Frame κ K) (P : Frame τ V)
    (si : finrank ℂ H = 2^Fintype.card ι) (sk : finrank ℂ K = 2^Fintype.card κ)
    (st : finrank ℂ V = 2^Fintype.card τ)
    (S : Matrix κ ι ℂ) (T : Matrix τ κ ℂ)

def scaledRows {ι : Type} [Fintype ι] {κ : Type} [DecidableEq κ]
    (S : Matrix κ ι ℂ) (r : ℝ) : Prop := S*S.conjTranspose = (r:ℂ) • (1 : Matrix κ κ ℂ)

omit [Fintype τ] [DecidableEq ι] in
theorem scaledRows.product {r u : ℝ} (p : scaledRows S r) (q : scaledRows T u) :
    scaledRows (T*S) (r*u) := by
  unfold scaledRows at *
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc S,p,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,q,smul_smul,Complex.ofReal_mul]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem block_scalar (r : ℝ) (l : List ι) :
    block F F si ((r:ℂ) • 1) (ket F.Y F.Ω l) = (r:ℂ)^l.length • ket F.Y F.Ω l := by
  induction l with
  | nil => rw [ket,block_omega,List.length_nil,pow_zero,one_smul]
  | cons i l ih =>
    rw [ket,block_Y,ih,row_eval,List.length_cons,pow_succ',mul_smul]
    simp [Matrix.smul_apply,Matrix.one_apply]

theorem block_basis (r : ℝ) (s : Finset ι) :
    block F F si ((r:ℂ) • 1) (F.basis si s) = (r:ℂ)^s.card • F.basis si s := by
  rw [F.basis_apply,block_scalar,length_toList]

theorem block_scalar_read (r : ℝ) (s : Finset ι) (v : H) :
    ⟪F.basis si s,block F F si ((r:ℂ) • 1) v⟫_ℂ =
       (r:ℂ)^s.card * ⟪F.basis si s,v⟫_ℂ := by
  have h : ((r:ℂ) • (1 : Matrix ι ι ℂ)).conjTranspose = (r:ℂ) • (1 : Matrix ι ι ℂ) := by
    simp
  rw [block_read,← h,← block_reverse F F si si,block_basis,inner_smul_left]
  simp

theorem block_commute (r : ℝ) (v : H) :
    block G G sk ((r:ℂ) • 1) (block F G sk S v) =
    block F G sk S (block F F si ((r:ℂ) • 1) v) := by
  rw [block_product,block_product,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem block_off (s : Finset ι) (t : Finset κ) (h : s.card ≠ t.card) :
    ⟪G.basis sk t,block F G sk S (F.basis si s)⟫_ℂ = 0 := by
  have u := congrArg (fun x => ⟪G.basis sk t,x⟫_ℂ) (block_commute F G si sk S 2 (F.basis si s))
  dsimp only at u
  rw [block_scalar_read,block_basis,map_smul,inner_smul_right] at u
  have ne : ((2:ℝ):ℂ)^t.card ≠ ((2:ℝ):ℂ)^s.card := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_pow,Ne,Complex.ofReal_inj]
    exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne h.symm
  exact (mul_eq_mul_right_iff.mp u).resolve_left ne

include si in
theorem block_gram {r : ℝ} (h : scaledRows S r) (v : K) :
    block F G sk S (pull F G sk S v) = block G G sk ((r:ℂ) • 1) v := by
  rw [←Matrix.conjTranspose_conjTranspose S] at *
  rw [←block_reverse G F sk si S.conjTranspose,block_product,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [show S*S.conjTranspose = _ from h]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.scaledRows.product
#print axioms XuGap.MagneticGrid.Centered.block_scalar
#print axioms XuGap.MagneticGrid.Centered.block_basis
#print axioms XuGap.MagneticGrid.Centered.block_scalar_read
#print axioms XuGap.MagneticGrid.Centered.block_commute
#print axioms XuGap.MagneticGrid.Centered.block_off
#print axioms XuGap.MagneticGrid.Centered.block_gram

/-!
# The exact squared norm and the contraction on each centered degree
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (F : Frame ι H) (G : Frame κ K)
    (si : finrank ℂ H = 2^Fintype.card ι) (sk : finrank ℂ K = 2^Fintype.card κ)
    (S : Matrix κ ι ℂ)

def slice (F : Frame ι H) (si : finrank ℂ H = 2^Fintype.card ι) (d : ℕ) (v : H) :=
  ∑ s : Finset ι, if s.card = d then ⟪F.basis si s,v⟫_ℂ • F.basis si s else 0

theorem slice_read (d : ℕ) (s : Finset ι) (v : H) :
    ⟪F.basis si s,slice F si d v⟫_ℂ = if s.card = d then ⟪F.basis si s,v⟫_ℂ else 0 := by
  unfold slice
  rw [inner_sum,sum_eq_single s]
  · split_ifs
    · rw [inner_smul_right,orthonormal_iff_ite.mp (F.basis si).orthonormal,if_pos rfl,mul_one]
    rw [inner_zero_right]
  · intro t _ ht
    split_ifs
    · rw [inner_smul_right,orthonormal_iff_ite.mp (F.basis si).orthonormal,if_neg ht.symm,mul_zero]
    rw [inner_zero_right]
  simp

theorem slice_above (d : ℕ) (h : Fintype.card ι < d) (v : H) : slice F si d v = 0 := by
  exact sum_eq_zero fun s _ => if_neg (ne_of_lt (s.card_le_univ.trans_lt h))

theorem sq_bound (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (b : u^2 ≤ v*u) : u ≤ v := by
  rcases hu.eq_or_lt with hu|hu
  · exact hu ▸ hv
  rw [sq] at b
  exact le_of_mul_le_mul_right b hu

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem slice_block (d : ℕ) (v : H) :
    slice G sk d (block F G sk S v) = block F G sk S (slice F si d v) := by
  suffices eq : ∀ t, ⟪G.basis sk t,slice G sk d (block F G sk S v)⟫_ℂ =
        ⟪G.basis sk t,block F G sk S (slice F si d v)⟫_ℂ by
    rw [←(G.basis sk).sum_repr' (slice G sk d _),←(G.basis sk).sum_repr' (block _ _ _ _ (slice _ _ _ _))]
    simp only [eq]
  intro t
  rw [slice_read]
  have expand : ⟪G.basis sk t,block F G sk S v⟫_ℂ =
      ∑ s : Finset ι, ⟪F.basis si s,v⟫_ℂ * ⟪G.basis sk t,block F G sk S (F.basis si s)⟫_ℂ := by
    conv => lhs; rw [←(F.basis si).sum_repr' v]
    simp only [map_sum,inner_sum,map_smul,inner_smul_right]
  rw [expand,slice,map_sum,inner_sum]
  split_ifs with ht
  · refine sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [map_smul,inner_smul_right]
    rw [map_zero,inner_zero_right,block_off F G si sk S s t (ht.symm ▸ hs),mul_zero]
  symm
  refine sum_eq_zero fun s _ => ?_
  split_ifs with hs
  · rw [map_smul,inner_smul_right,block_off F G si sk S s t (fun e => ht (e.symm.trans hs)),mul_zero]
  rw [map_zero,inner_zero_right]

include si in
theorem pull_square {r : ℝ} (h : scaledRows S r) (v : K) :
    ‖pull F G sk S v‖^2 =
      ∑ s : Finset κ, r^s.card * ‖⟪G.basis sk s,v⟫_ℂ‖^2 := by
  apply Complex.ofReal_inj.mp
  have hi (y : H) : ⟪y,y⟫_ℂ = (‖y‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,←hi,←block_read,block_gram F G si sk S h,
      ←(G.basis sk).sum_inner_mul_inner,Complex.ofReal_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [block_scalar_read,←mul_assoc,mul_comm _ ((r:ℂ)^s.card),mul_assoc,
    ←inner_conj_symm v (G.basis sk s),Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_pow]

include si in
theorem pull_le {r : ℝ} (h : scaledRows S r) (p : r ≤ 1) (q : 0 ≤ r) (v : K) :
    ‖pull F G sk S v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [pull_square F G si sk S h,←(G.basis sk).sum_sq_norm_inner v]
  exact sum_le_sum fun s _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ q p)

include si in
theorem block_le {r : ℝ} (h : scaledRows S r) (p : r ≤ 1) (q : 0 ≤ r) (v : H) :
    ‖block F G sk S v‖ ≤ ‖v‖ := by
  let w := block F G sk S v
  apply sq_bound _ _ (norm_nonneg _) (norm_nonneg _)
  change ‖w‖^2 ≤ ‖v‖ * ‖w‖
  have eq : ‖⟪w,w⟫_ℂ‖ = ‖w‖^2 := by rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
  rw [←eq,mul_comm]
  exact (norm_inner_le_norm (pull F G sk S w) v |>.trans
    (mul_le_mul_of_nonneg_right (pull_le F G si sk S h p q w) (norm_nonneg _))) |>
    (fun a => by rwa [←block_read] at a)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.slice_read
#print axioms XuGap.MagneticGrid.Centered.slice_above
#print axioms XuGap.MagneticGrid.Centered.sq_bound
#print axioms XuGap.MagneticGrid.Centered.slice_block
#print axioms XuGap.MagneticGrid.Centered.pull_square
#print axioms XuGap.MagneticGrid.Centered.pull_le
#print axioms XuGap.MagneticGrid.Centered.block_le

/-!
# Exact singular factors and loss above the retained rank
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (F : Frame ι H) (G : Frame κ K)
    (si : finrank ℂ H = 2^Fintype.card ι) (sk : finrank ℂ K = 2^Fintype.card κ)
    (S : Matrix κ ι ℂ)

theorem slice_twice (d : ℕ) (v : H) :
    slice F si d (slice F si d v) = slice F si d v := by
  conv => lhs; rw [slice]
  simp only [slice_read]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> rfl

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem block_above (d : ℕ) (h : Fintype.card κ < d) (v : H) :
    block F G sk S (slice F si d v) = 0 := by
  rw [←slice_block,slice_above G sk _ h]

include si in
theorem slice_pull_sq {r : ℝ} (h : scaledRows S r) (d : ℕ) (v : K) :
    ‖pull F G sk S (slice G sk d v)‖^2 = r^d * ‖slice G sk d v‖^2 := by
  rw [pull_square F G si sk S h,←(G.basis sk).sum_sq_norm_inner (slice _ _ _ _),Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [slice_read]
  split_ifs with hs
  · rw [hs]
  simp

include si in
theorem slice_pull_norm {r : ℝ} (h : scaledRows S r) (p : 0 ≤ r) (d : ℕ) (v : K) :
    ‖pull F G sk S (slice G sk d v)‖ = (Real.sqrt r)^d * ‖slice G sk d v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [slice_pull_sq F G si sk S h,mul_pow,←pow_mul,mul_comm d, pow_mul,Real.sq_sqrt p]

theorem slice_block_norm {r : ℝ} (h : scaledRows S r) (p : 0 ≤ r) (d : ℕ) (v : H) :
    ‖slice G sk d (block F G sk S v)‖ ≤ (Real.sqrt r)^d * ‖slice F si d v‖ := by
  let w := slice G sk d (block F G sk S v)
  apply sq_bound _ _ (norm_nonneg _) (by positivity)
  have eq : ‖⟪w,w⟫_ℂ‖ = ‖w‖^2 := by rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
  have e : ⟪w,w⟫_ℂ = ⟪pull F G sk S w,slice F si d v⟫_ℂ := by
    rw [←block_read,←slice_block]
  change ‖w‖^2 ≤ _ * ‖w‖
  rw [←eq,e]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  unfold w
  rw [slice_pull_norm F G si sk S h p]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.slice_twice
#print axioms XuGap.MagneticGrid.Centered.block_above
#print axioms XuGap.MagneticGrid.Centered.slice_pull_sq
#print axioms XuGap.MagneticGrid.Centered.slice_pull_norm
#print axioms XuGap.MagneticGrid.Centered.slice_block_norm

/-!
# Continuous action on a moving ket and on every exterior degree
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (F : Frame ι H) (G : Frame κ K)
    (si : finrank ℂ H = 2^Fintype.card ι) (sk : finrank ℂ K = 2^Fintype.card κ)
    {α : Type*} [TopologicalSpace α] {S : α → Matrix κ ι ℂ}
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

omit [FiniteDimensional ℂ K] in
theorem moving_word (h : ∀ i j, Continuous fun x => S x i j) (l : List κ) :
    Continuous fun x => pull F G sk (S x) (ket G.Y G.Ω l) := by
  induction l with
  | nil =>
    simp only [ket,pull_omega]
    exact continuous_const
  | cons i l ih =>
    simp only [ket,pull_Y,row_eval,Pi.star_apply]
    apply continuous_finset_sum
    intro j _
    exact (h i j).star.smul ((F.Y j).continuous_of_finiteDimensional.comp ih)

omit [FiniteDimensional ℂ K] in
theorem moving_pull (h : ∀ i j, Continuous fun x => S x i j) {v : α → K} (p : Continuous v) :
    Continuous fun x => pull F G sk (S x) (v x) := by
  have e (x : α) := congrArg (pull F G sk (S x)) (G.resolution sk (v x)).symm
  simp only [map_sum,map_smul] at e
  simp_rw [e]
  apply continuous_finset_sum
  intro s _
  exact (continuous_const.inner p).smul (moving_word F G sk h s.toList)

include si in
theorem moving_block (h : ∀ i j, Continuous fun x => S x i j) {v : α → H} (p : Continuous v) :
    Continuous fun x => block F G sk (S x) (v x) := by
  simp_rw [block_reverse F G si sk]
  exact moving_pull G F si (fun i j => (h j i).star) p

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.moving_word
#print axioms XuGap.MagneticGrid.Centered.moving_pull
#print axioms XuGap.MagneticGrid.Centered.moving_block
