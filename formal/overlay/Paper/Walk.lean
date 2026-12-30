import Paper.Center
import Paper.Wilson

/-! # Signed hopping errors along the actual averaging paths

The overlap hops on the matter lattice. A forward matter hop uses two
successive gauge links. A backward hop reverses the two links as well
as inverting them. The block average omits all seam signs. -/

namespace Paper.Center
open Matrix
noncomputable section
variable {N : ℕ+}

/-- One path in the two spacing conventions. -/
lemma lift (U : GaugeField (N*2)) (w : List Step) (x : Lattice N) :
    transport U (fineSite x) (w.flatMap fun e => [e,e])=transport (fermionLinks U) x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨i,b⟩
    cases b
    · have a := site_twice (x-unitStep i) i
      rw [sub_add_cancel] at a
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,transport,move,Bool.false_eq_true,
        if_false,fermionLinks,_root_.mul_inv_rev,mul_assoc]
      rw [a,add_sub_cancel_right,add_sub_cancel_right]
      exact congrArg (fun t => _ * (_ * t)) (ih (x-unitStep i))
    · simp only [List.flatMap_cons,List.cons_append,List.nil_append,transport,move,if_true,
        fermionLinks,mul_assoc]
      rw [← site_twice]
      exact congrArg (fun t => _ * (_ * t)) (ih (x+unitStep i))

lemma double (d : Fin 4 → Fin 3) :
    (toCell 1 d).flatMap (fun e => [e,e]) = toCell 2 d := by
  simp only [toCell,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_append]
  split_ifs <;> rfl

lemma middle (x : Lattice N) : fineSite (cellSite x 0)=centerSite (fineSite x) := by
  have h := arrive_site x 0
  simpa [toCell,List.ofFn_succ,arrive] using h.symm

lemma end_site (x : Lattice N) (d : Fin 4 → Fin 3) :
    arrive (cellSite x 0) (toCell 1 d)=cellSite x d := by
  rw [arrive_cell]
  funext i
  have zero : shift 0=0 := rfl
  simp only [cellSite,Pi.zero_apply,zero,add_zero,Nat.cast_one,one_mul,Int.cast_add]

lemma paths (U : GaugeField (N*3*2)) (x : Lattice N) (d : Fin 4 → Fin 3) :
    transport U (centerSite (fineSite x)) (toCell 2 d)=
      transport (fermionLinks U) (cellSite x 0) (toCell 1 d) := by
  rw [← middle,← double,lift]

/-- Unsigned rotation on a transported color vector. -/
def turn : SU2 →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 3)) :=
  rotation.comp adjointHom

variable (cut : Lattice N) (V : GaugeField N)
variable (ψ : Lattice N → EuclideanSpace ℂ (Fin 3))

/-- The norm on the directed edge, always read in its positive orientation. -/
def error (x : Lattice N) (i : Fin 4) : ℝ :=
  ‖rotation (gluinoLink cut V (x,i)) (ψ (x+unitStep i))-ψ x‖

private lemma forward (x : Lattice N) (i : Fin 4) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ‖turn (V (x,i)) (ψ (x+unitStep i))-(s:ℝ) • ψ x‖=error cut V ψ x i := by
  by_cases h : x i=cut i
  · refine ⟨-1,Or.inr rfl,?_⟩
    have e (v : EuclideanSpace ℂ (Fin 3)) :
        rotation (gluinoLink cut V (x,i)) v= -turn (V (x,i)) v := by
      ext j
      change (rotation _ v) j= -(rotation (adjointHom (V (x,i))) v) j
      rw [rotation_apply,rotation_apply,gluinoLink,if_pos h,neg_one_mul]
      change ((-adjoint (V (x,i))) *ᵥ v.ofLp) j= -((adjoint (V (x,i))) *ᵥ v.ofLp) j
      rw [neg_mulVec]; rfl
    rw [error,e]
    simp only [Int.cast_neg,Int.cast_one,neg_one_smul,sub_eq_add_neg]
    rw [← neg_add,norm_neg]
    simp
  · refine ⟨1,Or.inl rfl,?_⟩
    simp only [error,gluinoLink,h,if_false,one_mul,Int.cast_one,one_smul]
    rfl

private lemma edge (x : Lattice N) (s : Step) :
    ∃ z : ℤ, (z=1 ∨ z= -1) ∧
    ‖turn (if s.2 then V (x,s.1) else (V (x-unitStep s.1,s.1))⁻¹)
       (ψ (move x s))-(z:ℝ) • ψ x‖=error cut V ψ (if s.2 then x else x-unitStep s.1) s.1 := by
  rcases s with ⟨i,b⟩
  cases b
  · obtain ⟨z,h,e⟩ := forward cut V ψ (x-unitStep i) i
    rw [sub_add_cancel] at e
    refine ⟨z,h,?_⟩
    simp only [move,Bool.false_eq_true,if_false,← e]
    rw [← (turn (V (x-unitStep i,i))).norm_map,map_sub,map_smul,map_inv]
    have r (g : SU2) (v : EuclideanSpace ℂ (Fin 3)) : turn g ((turn g)⁻¹ v)=v :=
      (turn g).apply_symm_apply v
    rw [r]
    rcases h with rfl|rfl
    · simpa using norm_sub_rev (ψ (x-unitStep i)) (turn (V (x-unitStep i,i)) (ψ x))
    · simp [sub_eq_add_neg,add_comm]
  · exact forward cut V ψ x i

/-- Sum of the squared hop errors along this path. -/
def cost (x : Lattice N) : List Step → ℝ
  | [] => 0
  | s::w => (error cut V ψ (if s.2 then x else x-unitStep s.1) s.1)^2 + cost (move x s) w

lemma cost_nonneg (x : Lattice N) (w : List Step) : 0 ≤ cost cut V ψ x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons s w ih => rw [cost]; exact add_nonneg (sq_nonneg _) (ih _)

private lemma cauchy {a b K : ℝ} {k : ℕ} (u : 0≤K) (e : b^2 ≤ k*K) :
    (a+b)^2 ≤ ((k+1:ℕ):ℝ)*(a^2+K) := by
  push_cast
  by_cases p : k=0
  · subst k
    norm_num at e ⊢
    have : b=0 := by nlinarith
    subst b
    linarith
  have t : 0<(k:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ t
  nlinarith [sq_nonneg ((k:ℝ)*a-b),mul_le_mul_of_nonneg_left e t.le]

/-- Each path has a single sign, even if it crosses several seams. -/
theorem walk (x : Lattice N) (w : List Step) :
    ∃ z : ℤ, (z=1 ∨ z= -1) ∧
      ‖turn (transport V x w) (ψ (arrive x w))-(z:ℝ) • ψ x‖^2 ≤
        (w.length:ℝ)*cost cut V ψ x w := by
  induction w generalizing x with
  | nil => exact ⟨1,Or.inl rfl,by simp [transport,arrive]⟩
  | cons s w ih =>
    obtain ⟨z,h,e⟩ := edge cut V ψ x s
    obtain ⟨t,j,k⟩ := ih (move x s)
    let A := turn (if s.2 then V (x,s.1) else (V (x-unitStep s.1,s.1))⁻¹)
    let a := turn (transport V (move x s) w) (ψ (arrive (move x s) w))
    let r := ψ (move x s)
    refine ⟨t*z,by rcases j with rfl|rfl <;> rcases h with rfl|rfl <;> simp,?_⟩
    have p : ‖A a-((t*z:ℤ):ℝ) • ψ x‖ ≤
        ‖A r-(z:ℝ) • ψ x‖ + ‖a-(t:ℝ) • r‖ := by
      have u : ‖(t:ℝ) • (A r-(z:ℝ) • ψ x)‖=‖A r-(z:ℝ) • ψ x‖ := by
        rcases j with rfl|rfl <;> simp
        exact norm_sub_rev _ _
      have v : A a-((t*z:ℤ):ℝ) • ψ x =
          (t:ℝ) • (A r-(z:ℝ) • ψ x) + A (a-(t:ℝ) • r) := by
        rw [map_sub,map_smul,smul_sub,Int.cast_mul,mul_smul]; abel
      rw [v]
      exact (norm_add_le _ _).trans (by rw [u,A.norm_map])
    rw [transport,map_mul,arrive,cost,List.length_cons]
    refine (pow_le_pow_left₀ (norm_nonneg _) p 2).trans ?_
    change ‖A r-(z:ℝ) • ψ x‖=_ at e
    rw [e]
    exact cauchy (cost_nonneg _ _ _ _ _) k

/-- Sum over starting sites. Each translation is a permutation. -/
lemma total (w : List Step) :
    ∑ x, cost cut V ψ x w =
      (w.map fun s => ∑ x, error cut V ψ x s.1 ^ 2).sum := by
  induction w with
  | nil => simp [cost]
  | cons s w ih =>
    rcases s with ⟨i,b⟩
    cases b
    · simp only [cost,move,Bool.false_eq_true,if_false,Finset.sum_add_distrib,List.map_cons,
        List.sum_cons,← ih]
      exact congrArg₂ (·+·) ((Equiv.subRight (unitStep i)).sum_comp fun x => error cut V ψ x i ^ 2)
        ((Equiv.subRight (unitStep i)).sum_comp fun x => cost cut V ψ x w)
    · simp only [cost,move,if_true,Finset.sum_add_distrib,List.map_cons,List.sum_cons,← ih]
      exact congrArg (_+·) (Equiv.sum_comp (Equiv.addRight (unitStep i)) fun x => cost cut V ψ x w)

lemma directions (d : Fin 4 → Fin 3) (f : Fin 4 → ℝ) (p : ∀ i, 0 ≤ f i) :
    ((toCell 1 d).map fun s => f s.1).sum ≤ ∑ i, f i := by
  let t (i : Fin 4) := if d i = 0 then [] else List.replicate 1 (i,decide (d i = 1))
  have h (i : Fin 4) : ((t i).map fun s => f s.1).sum ≤ f i := by
    unfold t
    split_ifs <;> simp [p i]
  change (((List.ofFn t).flatten).map fun s => f s.1).sum ≤ _
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.map_append,
    List.sum_append,List.map_nil,List.sum_nil,add_zero,Fin.sum_univ_four]
  simp only [add_assoc]
  exact add_le_add (h 0) (add_le_add (h 1) (add_le_add (h 2) (h 3)))

lemma hops (d : Fin 4 → Fin 3) : (toCell 1 d).length ≤ 4 := by
  have h := directions d (fun _ => 1) (by simp)
  simpa using h

/-- A bound uniform in the cut, summed over cell centers for one fixed offset. -/
lemma centers (c : Lattice (N*3)) (W : GaugeField (N*3))
    (v : Lattice (N*3) → EuclideanSpace ℂ (Fin 3)) (d : Fin 4 → Fin 3) :
    ∑ x : Lattice N, cost c W v (cellSite x 0) (toCell 1 d) ≤
      ∑ i, ∑ y, error c W v y i ^ 2 := by
  have g := total c W v (toCell 1 d)
  rw [sum] at g
  have t := directions d (fun i => ∑ y, error c W v y i ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← g] at t
  refine le_trans ?_ t
  refine Finset.sum_le_sum fun x _ => ?_
  exact Finset.single_le_sum (f:=fun e => cost c W v (cellSite x e) (toCell 1 d))
    (fun _ _ => cost_nonneg _ _ _ _ _) (Finset.mem_univ _)

end
end Paper.Center
