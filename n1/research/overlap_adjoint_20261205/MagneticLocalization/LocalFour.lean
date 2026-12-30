import CompareSwitch
import LocalMesh

/-!
# Sharp cost of the adjoint in the original counting norm on all four spins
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
variable {x y f g u v w : Fields n}

open Matrix
def actColumn (A : Matrix (Slot n) (Slot m) ℂ) (u : Fields m) : Fields n :=
  (flatten n).symm (A *ᵥ flatten m u)

theorem column_inner (A : Matrix (Slot n) (Slot m) ℂ) (u : Fields m) (v : Fields n) :
    ⟪actColumn A u,v⟫_ℂ = ⟪u,actColumn Aᴴ v⟫_ℂ := by
  rw [flatten_inner,flatten_inner]
  simp only [actColumn,LinearEquiv.apply_symm_apply,star_mulVec,dotProduct_mulVec]

theorem column_comp (A : Matrix (Slot n) (Slot m) ℂ) (B : Matrix (Slot m) (Slot k) ℂ)
    (u : Fields k) : actColumn (A*B) u = actColumn A (actColumn B u) := by
  simp only [actColumn,LinearEquiv.apply_symm_apply,mulVec_mulVec]

theorem column_scale (A : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (u : Fields m) :
    actColumn (c • A) u = c • actColumn A u := by
  simp only [actColumn,smul_mulVec_assoc,map_smul]

theorem column_self (u : Fields n) : actColumn 1 u = u := by
  simp [actColumn]

theorem scaledRows.column_eq {A : Matrix (Slot n) (Slot m) ℂ} {r : ℝ}
    (h : scaledRows A r) (u : Fields n) :
    ‖actColumn Aᴴ u‖^2 = r*‖u‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    ←show ⟪actColumn Aᴴ u,actColumn Aᴴ u⟫_ℂ = (‖actColumn Aᴴ u‖:ℂ)^2 from
      inner_self_eq_norm_sq_to_K _,←show ⟪u,u⟫_ℂ = (‖u‖:ℂ)^2 from inner_self_eq_norm_sq_to_K u,column_inner,
    conjTranspose_conjTranspose,←column_comp,show A*Aᴴ = _ from h,column_scale,
    column_self,inner_smul_right]

theorem scaledRows.column_le {A : Matrix (Slot n) (Slot m) ℂ}
    (h : scaledRows A 1) (u : Fields m) : ‖actColumn A u‖ ≤ ‖u‖ := by
  have e : ‖actColumn Aᴴ (actColumn A u)‖ = ‖actColumn A u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [h.column_eq,one_mul]
  have l := norm_inner_le_norm (𝕜:=ℂ) u (actColumn Aᴴ (actColumn A u))
  rw [←column_inner,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),e,sq] at l
  by_cases p : ‖actColumn A u‖ = 0
  · rw [p]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right l (lt_of_le_of_ne (norm_nonneg _) (Ne.symm p))

theorem dilation.column_bound {A : Matrix (Slot n) (Slot m) ℂ} {r : ℝ}
    (h : dilation A r) (u : Fields n) :
    ‖actColumn Aᴴ u‖^2 ≤ r*‖u‖^2 := by
  obtain ⟨k,_,R,T,p,q,rfl⟩ := h
  rw [conjTranspose_mul,conjTranspose_conjTranspose,column_comp,←p.column_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (q.column_le _) 2

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.column_inner
#print axioms XuGap.MagneticGrid.Centered.column_comp
#print axioms XuGap.MagneticGrid.Centered.column_scale
#print axioms XuGap.MagneticGrid.Centered.column_self
#print axioms XuGap.MagneticGrid.Centered.scaledRows.column_eq
#print axioms XuGap.MagneticGrid.Centered.scaledRows.column_le
#print axioms XuGap.MagneticGrid.Centered.dilation.column_bound

/-!
# Range, chirality and the squared field bound under products and sampling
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
variable {x y f g u v w : Fields n}

open Matrix

def inRange (A : Matrix (Slot n) (Slot m) ℂ) (d : ℝ) :=
  ∀ i j, A i j ≠ 0 → reaches d i.1 j.1 ∧ (i.2.1 < 2 → j.2.1 < 2)

structure rowEstimate (A : Matrix (Slot n) (Slot m) ℂ) (d r : ℝ) : Prop where
  reach : inRange A d
  pos : 0 ≤ r
  bound : ∀ u : Fields n, ‖actColumn Aᴴ u‖^2 ≤ r*‖u‖^2

variable {A : Matrix (Slot n) (Slot m) ℂ} {B : Matrix (Slot m) (Slot k) ℂ}
    {d e r s : ℝ}

theorem inRange.increase (h : inRange A d) (p : d ≤ e) : inRange A e :=
  fun i j a => ⟨(h i j a).1.mono p,(h i j a).2⟩

theorem inRange.mul (h : inRange A d) (g : inRange B e) : inRange (A*B) (d+e) := by
  intro i j u
  rw [mul_apply] at u
  obtain ⟨l,_,p⟩ := exists_ne_zero_of_sum_ne_zero u
  obtain ⟨v,w⟩ := h i l (left_ne_zero_of_mul p)
  obtain ⟨x,y⟩ := g l j (right_ne_zero_of_mul p)
  exact ⟨v.trans x,y ∘ w⟩

theorem inRange.average {α : Type} [Fintype α] {P : α → Matrix (Slot n) (Slot m) ℂ}
    (h : ∀ a, inRange (P a) d) : inRange (meanRows P) d := by
  intro i j u
  rw [meanRows,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply] at u
  obtain ⟨a,_,v⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul u)
  exact h a i j v

theorem inRange.plus (h : inRange A d) {u : Fields n} (q : u ∈ physicalPlus n) :
    actColumn Aᴴ u ∈ physicalPlus m := by
  rw [physicalPlus_iff] at q ⊢
  intro x j
  suffices ∀ l : Fin 4, ¬l < 2 → flatten m (actColumn Aᴴ u) (x,l,j) = 0 from
    ⟨this 2 (by decide),this 3 (by decide)⟩
  intro l p
  rw [actColumn,LinearEquiv.apply_symm_apply,Matrix.mulVec,dotProduct]
  apply sum_eq_zero
  rintro ⟨y,t,i⟩ _
  rw [conjTranspose_apply]
  by_cases b : A (y,t,i) (x,l,j) = 0
  · rw [b,star_zero,zero_mul]
  have c : ¬t < 2 := fun r => p ((h _ _ b).2 r)
  have a : t = 2 ∨ t = 3 := by omega
  change _ * u y i t = 0
  rcases a with rfl|rfl
  · rw [(q y i).1,mul_zero]
  rw [(q y i).2,mul_zero]

theorem inRange.applied (h : inRange A d) :
    supported d (fun i => actColumn Aᴴ (fieldUnit i 0)) := by
  intro i x u
  by_contra p
  apply u
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro l
  change flatten m (actColumn Aᴴ (fieldUnit i 0)) (x,l,j) = 0
  rw [actColumn,LinearEquiv.apply_symm_apply,fieldUnit,LinearEquiv.apply_symm_apply,
    Matrix.mulVec,dotProduct]
  apply sum_eq_zero
  intro k _
  by_cases a : k = (i.1,0,i.2)
  · subst k
    have e : A (i.1,0,i.2) (x,l,j) = 0 := by
      by_contra v
      exact p (h _ _ v).1
    rw [conjTranspose_apply,e,star_zero,zero_mul]
  rw [Pi.single_eq_of_ne a,mul_zero]

theorem rowEstimate.id (n : ℕ) : rowEstimate (1 : Op n) 0 1 := by
  refine ⟨?_,zero_le_one,fun u => ?_⟩
  · intro i j h
    by_cases e : i = j
    · subst j
      exact ⟨reaches.self _,fun x => x⟩
    exact (h (Matrix.one_apply_ne e)).elim
  rw [conjTranspose_one,column_self,one_mul]

theorem rowEstimate.adjust (h : rowEstimate A d r) (p : d ≤ e) (q : r ≤ s) :
    rowEstimate A e s :=
  ⟨h.reach.increase p,h.pos.trans q,fun u =>
    (h.bound u).trans (mul_le_mul_of_nonneg_right q (sq_nonneg _))⟩

theorem rowEstimate.mul (h : rowEstimate A d r) (q : rowEstimate B e s) :
    rowEstimate (A*B) (d+e) (r*s) := by
  refine ⟨h.reach.mul q.reach,mul_nonneg h.pos q.pos,fun u => ?_⟩
  rw [conjTranspose_mul,column_comp,mul_comm r s,mul_assoc]
  exact (q.bound _).trans (mul_le_mul_of_nonneg_left (h.bound _) q.pos)

theorem rowEstimate.mean {α : Type} [Fintype α] [Nonempty α] (P : α → Matrix (Slot n) (Slot m) ℂ)
    (h : ∀ i, inRange (P i) d) (g : ∀ i, scaledRows (P i) r) (p : 0 ≤ r) :
    rowEstimate (meanRows P) d r :=
  ⟨inRange.average h,p,(mean_dilation _ g).column_bound⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.inRange.increase
#print axioms XuGap.MagneticGrid.Centered.inRange.mul
#print axioms XuGap.MagneticGrid.Centered.inRange.average
#print axioms XuGap.MagneticGrid.Centered.inRange.plus
#print axioms XuGap.MagneticGrid.Centered.inRange.applied
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.id
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.adjust
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.mul
#print axioms XuGap.MagneticGrid.Centered.rowEstimate.mean

/-!
# Each placement of the actual magnetic row, with its exact fitted factor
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
variable {x y f g u v w : Fields n}

open Matrix
variable [NeZero n] [NeZero m]

theorem shifted_reaches (a : Odd m) (z : ℝ) (U : Config (n*m)) (q : Placement m) :
    inRange (shiftedRows n m z U q) (2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹)) := by
  intro i j h
  let E := placed n m q
  have p : i.1 = (E.symm j.1).1 ∧ i.2.1 = j.2.1 := by
    by_contra g
    exact h (if_neg g)
  refine ⟨?_,fun l => p.2 ▸ l⟩
  rw [p.1]
  have g := four_radius a (E.symm j.1).1 q (E.symm j.1).2
  change reaches _ _ (E (E.symm j.1)) at g
  rwa [Equiv.apply_symm_apply] at g

theorem smooth_estimate (a : Odd m) (z : ℝ) (U : Config (n*m)) :
    rowEstimate (smoothRows n m z U) (2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹)) (Real.exp z / m) :=
  rowEstimate.mean _ (shifted_reaches a z U) (shifted_gram z U) (by positivity)

theorem smooth_layer {L : ℕ} [NeZero L] (a : Odd L) (e : n = m*L) (z : ℝ)
    (h : Real.exp z ≤ L) (U : Config n) :
    rowEstimate ((Layer.smooth n m L e z h).S U)
      (2*((m:ℝ)⁻¹-(n:ℝ)⁻¹)) (Real.exp z / L) := by
  subst n
  exact smooth_estimate a z U

variable {t : PrimaryHistory} {σ : HistoryScale}

theorem Schedule.local_layer (z : Schedule t σ) (h : TaylorHistory t σ)
    (a : Odd σ.L) (i : ℕ) (hi : i < t.depth) (U : Config (t.side i)) :
    rowEstimate ((z.layer h i hi).S U)
      (2*((t.side (i+1):ℝ)⁻¹-(t.side i:ℝ)⁻¹)) (Real.exp (z.wave i) / σ.L) := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  unfold layer
  exact smooth_layer a _ _ _ _

def revised {α : Type} [Fintype α] (z : ℝ) (U : Config (n*m))
    (D : Op n) (V : Placement m → α → Op (n*m)) :=
  meanRows (fun p : Placement m × α => D * shiftedRows n m z U p.1 * V p.1 p.2)

theorem revised_bound {α : Type} [Fintype α] [Nonempty α] (a : Odd m) (z : ℝ)
    (U : Config (n*m)) (D : Op n) (V : Placement m → α → Op (n*m)) {r d : ℝ}
    (hr : 0 ≤ r) (norm : scaledRows D r) (diagonal : inRange D 0)
    (unit : ∀ q l, scaledRows (V q l) 1) (small : ∀ q l, inRange (V q l) d) :
    rowEstimate (revised z U D V) (2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹)+d)
      (r*Real.exp z / m) := by
  refine rowEstimate.mean _ (fun p => ?_) (fun p => ?_) (by positivity)
  · simpa only [zero_add] using (diagonal.mul (shifted_reaches a z U p.1)).mul (small p.1 p.2)
  · have j := scaledRows.product _ _ (shifted_gram z U p.1) norm
    have g := scaledRows.product _ _ (unit p.1 p.2) j
    rw [one_mul,div_mul_eq_mul_div,mul_comm (Real.exp z) r] at g
    exact g

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.shifted_reaches
#print axioms XuGap.MagneticGrid.Centered.smooth_estimate
#print axioms XuGap.MagneticGrid.Centered.smooth_layer
#print axioms XuGap.MagneticGrid.Centered.Schedule.local_layer
#print axioms XuGap.MagneticGrid.Centered.revised_bound
