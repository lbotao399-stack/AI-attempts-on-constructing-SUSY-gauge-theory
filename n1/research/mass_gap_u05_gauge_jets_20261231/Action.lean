import TensorJets.Interpreter
import TensorJets.Expressions
import TensorJets.Weights

/-! # Induced variations on the smooth quotient -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {c : Fin 3}
variable {w v : R4 → Fin 3 → ℂ}

section
variable {s u : ℝ} {ρ σ : Fin 4}
open JetExpr
variable {e : JetExpr}

/-! Both infinitesimal actions preserve the full ideal of smooth identities. -/

theorem pull_linear (Φ : Smooth) (i j : Fin 4) (P : Raw) :
    Flow (0:ℝ) 1 (fun s => readPull Φ i j s 0 P) (Φ.value (slide i j P)) := by
  have d := lift_flow (x := (0:ℝ)) (v := 1) (fun s => readPull Φ i j s 0)
    (fun p => linearTerm p.2 (drag i j p.1)) (by
      intro p
      simp only [pull_generator,pull_identity,Complex.ofReal_zero]
      exact (linear_flow _ _).map Φ.value.toLinearMap) P
  rw [pull_identity] at d
  exact d

theorem pull_quadratic (Φ : Smooth) (i : Fin 4) (P : Raw) :
    Flow (0:ℝ) 1 (fun u => readPull Φ i i 0 u P) (Φ.value (bend i P)) := by
  have d := lift_flow (x := (0:ℝ)) (v := 1) (readPull Φ i i 0)
    (fun p => quadraticTerm p.2 (drag i i p.1)) (by
      intro p
      simp only [pull_generator,pull_identity,Complex.ofReal_zero]
      exact (quadratic_flow _ _).map Φ.value.toLinearMap) P
  rw [pull_identity] at d
  exact d

theorem slide_zero (i j : Fin 4) (h : P ∈ classicalZero) : slide i j P ∈ classicalZero := by
  apply mem_zero.mpr
  intro Φ
  have z : (fun s => readPull Φ i j s 0 P) = (fun _ => 0) :=
    funext fun s => mem_zero.mp h (pull Φ i j s 0)
  have d := pull_linear Φ i j P
  rw [z] at d
  exact d.unique (Flow.const _ _ _)

theorem bend_zero (i : Fin 4) (h : P ∈ classicalZero) : bend i P ∈ classicalZero := by
  apply mem_zero.mpr
  intro Φ
  have z : (fun u => readPull Φ i i 0 u P) = (fun _ => 0) :=
    funext fun u => mem_zero.mp h (pull Φ i i 0 u)
  have d := pull_quadratic Φ i P
  rw [z] at d
  exact d.unique (Flow.const _ _ _)

end

/-! Induced operators on the original quotient, numbered by Euclidean axes. -/

def pushSlide (i j : Fin 4) : Module.End ℂ Classical :=
  classicalZero.mapQ classicalZero (slide i j) (fun _ h => slide_zero i j h)

def pushBend (i : Fin 4) : Module.End ℂ Classical :=
  classicalZero.mapQ classicalZero (bend i) (fun _ h => bend_zero i h)

def X (i j : Fin 4) : Module.End ℂ Label :=
  (pushSlide (i-1) (j-1)).restrict (fun z hz => by
    obtain ⟨n,P,hP,hV⟩ := label_rep ⟨z,hz⟩
    have e : z = classicalZero.mkQ P := congrArg Subtype.val hV
    rw [e]
    exact (labelAt _ (slide_poly (i-1) (j-1) hP)).property)

def H (i : Fin 4) : Module.End ℂ Label :=
  (pushBend (i-1)).restrict (fun z hz => by
    obtain ⟨n,P,hP,hV⟩ := label_rep ⟨z,hz⟩
    have e : z = classicalZero.mkQ P := congrArg Subtype.val hV
    rw [e]
    exact (labelAt _ (bend_poly (i-1) hP)).property)

theorem X_rep (i j : Fin 4) (h : V.1 = classicalZero.mkQ P) :
    (X i j V).1 = classicalZero.mkQ (slide (i-1) (j-1) P) := by
  change pushSlide (i-1) (j-1) V.1 = _
  rw [h]
  rfl

theorem H_rep (i : Fin 4) (h : V.1 = classicalZero.mkQ P) :
    (H i V).1 = classicalZero.mkQ (bend (i-1) P) := by
  change pushBend (i-1) V.1 = _
  rw [h]
  rfl

theorem X_dim (i j : Fin 4) (h : V ∈ Label.dim n) : X i j V ∈ Label.dim n := by
  obtain ⟨P,hP,hV⟩ := h
  exact ⟨_,slide_poly _ _ hP,(X_rep i j (V := V) hV.symm).symm⟩

theorem H_dim (i : Fin 4) (h : V ∈ Label.dim n) : H i V ∈ Label.dim (n-2) := by
  obtain ⟨P,hP,hV⟩ := h
  exact ⟨_,bend_poly _ hP,(H_rep i (V := V) hV.symm).symm⟩

theorem X_comm (i j k : Fin 4) (V : Label) :
    X i j (D k V) = D k (X i j V) + if k = i then D j V else 0 := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [X_rep _ _ (D_rep _ h rfl),slide_total]
  by_cases e : k = i
  · subst k
    rw [if_pos rfl,if_pos rfl,map_add,Submodule.coe_add,
      D_rep _ (slide_poly _ _ h) (X_rep _ _ rfl),D_rep _ h rfl]
  have a : k - 1 ≠ i - 1 := fun t => e (sub_left_inj.mp t)
  rw [if_neg a,if_neg e,add_zero,add_zero,D_rep _ (slide_poly _ _ h) (X_rep _ _ rfl)]

theorem H_comm (i k : Fin 4) (V : Label) :
    H i (D k V) = D k (H i V) + if k = i then X i i V else 0 := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  rw [H_rep _ (D_rep _ h rfl),bend_total]
  by_cases e : k = i
  · subst k
    rw [if_pos rfl,if_pos rfl,map_add,Submodule.coe_add,
      D_rep _ (bend_poly _ h) (H_rep _ rfl),X_rep _ _ rfl]
  have a : k - 1 ≠ i - 1 := fun t => e (sub_left_inj.mp t)
  rw [if_neg a,if_neg e,add_zero,add_zero,D_rep _ (bend_poly _ h) (H_rep _ rfl)]

/-! Brackets on the quotient and the opposite-index identity. -/

theorem H_diagonal (i : Fin 4) (V : Label) :
    H i (X i i V) = X i i (H i V) + H i V := by
  obtain ⟨P,h⟩ := exists_raw V
  apply Subtype.ext
  rw [H_rep _ (X_rep _ _ h),Submodule.coe_add,
    X_rep _ _ (H_rep _ h),H_rep _ h,bend_slide,map_add]

theorem X_cross (i j k l : Fin 4) (V : Label) :
    X i j (X k l V) =
      X k l (X i j V) + delta i l • X k j V - delta k j • X i l V := by
  obtain ⟨P,h⟩ := exists_raw V
  apply Subtype.ext
  rw [X_rep _ _ (X_rep _ _ h),slide_slide,map_sub,map_add,map_smul,map_smul,
    Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    X_rep _ _ (X_rep _ _ h),X_rep _ _ h,X_rep _ _ h]
  simp only [delta,sub_left_inj]

theorem X_diagonal (i j : Fin 4) (V : Label) :
    X i i (X j j V) = X j j (X i i V) := by
  by_cases e : i = j
  · rw [e]
  rw [X_cross]
  simp [delta,e,Ne.symm e]

theorem X_up (i j : Fin 4) (h : i ≠ j) (V : Label) :
    X i i (X j i V) = X j i (X i i V) + X j i V := by
  rw [X_cross]
  simp [delta,h]

theorem X_down (i j : Fin 4) (h : i ≠ j) (V : Label) :
    X i j (X i i V) = X i i (X i j V) + X i j V := by
  rw [X_cross]
  simp [delta,h.symm]

theorem X_switch (i j : Fin 4) (V : Label) :
    X i j (X j i V) - X j i (X i j V) = X j j V - X i i V := by
  rw [X_cross]
  unfold delta
  rw [if_pos rfl,if_pos rfl,one_smul,one_smul]
  abel

/-! Positivity and the total weight identity after passing to classical labels. -/

theorem shifted_rep (i : Fin 4) (h : V.1 = classicalZero.mkQ P) :
    (shifted (X i i) V).1 = classicalZero.mkQ (shifted (slide (i-1) (i-1)) P) := by
  rw [shifted_apply,shifted_apply,Submodule.coe_add,X_rep _ _ h,h,map_add]

theorem sift_X_rep (i : Fin 4) (h : V.1 = classicalZero.mkQ P) (m : ℕ) :
    (sift (shifted (X i i)) m V).1 =
      classicalZero.mkQ (sift (shifted (slide (i-1) (i-1))) m P) := by
  induction m generalizing V P with
  | zero => exact h
  | succ m ih =>
    rw [sift_step,sift_step,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      ih h,ih (shifted_rep i h),map_sub,map_smul]

theorem X_positive (i : Fin 4) (c : ℝ) (hc : 0 < c) (V : Label)
    (h : X i i V + (c:ℂ) • V = 0) : V = 0 := by
  obtain ⟨n,P,hP,rfl⟩ := label_rep V
  apply sift_negative _ _ hc _ h (n+1)
  apply Subtype.ext
  rw [sift_X_rep _ (P := P) rfl,sift_slide _ hP.1,map_zero]
  rfl

theorem X_weight (h : V ∈ Label.dim n) :
    (∑ i, X i i V) + (3/2:ℂ) • charge V - ((n:ℂ)/2) • V ∈ Label.dim (n-1) := by
  obtain ⟨P,g,e⟩ := h
  have u : V.1 = classicalZero.mkQ P := e.symm
  refine ⟨_,balance_poly g,?_⟩
  change classicalZero.mkQ _ = ((∑ i, X i i V) + (3/2:ℂ) • charge V - ((n:ℂ)/2) • V : Label).val
  rw [map_sub,map_add,map_sum,map_smul,map_smul,Submodule.coe_sub,Submodule.coe_add,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    charge_rep g u]
  simp only [X_rep _ _ u,u]
  have d := (Equiv.subRight (1:Fin 4)).sum_comp
    (fun i => classicalZero.mkQ (slide i i P))
  rw [← d]
  rfl

#print axioms TensorJets.pull_linear
#print axioms TensorJets.pull_quadratic
#print axioms TensorJets.slide_zero
#print axioms TensorJets.bend_zero
#print axioms TensorJets.pushSlide
#print axioms TensorJets.pushBend
#print axioms TensorJets.X
#print axioms TensorJets.H
#print axioms TensorJets.X_rep
#print axioms TensorJets.H_rep
#print axioms TensorJets.X_dim
#print axioms TensorJets.H_dim
#print axioms TensorJets.X_comm
#print axioms TensorJets.H_comm
#print axioms TensorJets.H_diagonal
#print axioms TensorJets.X_cross
#print axioms TensorJets.X_diagonal
#print axioms TensorJets.X_up
#print axioms TensorJets.X_down
#print axioms TensorJets.X_switch
#print axioms TensorJets.shifted_rep
#print axioms TensorJets.sift_X_rep
#print axioms TensorJets.X_positive
#print axioms TensorJets.X_weight

end TensorJets
end
