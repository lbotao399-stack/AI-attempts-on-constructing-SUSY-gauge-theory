import TargetReconstruction.AlgebraFromLower.PassA

/-! # Passing the algebra from the lower labels to all labels -/

namespace TargetReconstruction.LowerAlgebra
open Paper Lower.Passage Words
noncomputable section

namespace A_Pass
open Lower

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {W : Word V → ℂ} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}
  {M : Submodule ℂ V} {J K : Fin 4 → V} {D D' : V →ₗ[ℂ] V} {s : Fin 4 → ℂ}
  {p q w : Word V} {χ ψ : Test}

/-- At one field the minus sign in the defect cancels the derivative sign. -/
theorem field (h : Calc o W G d) (s : Fin 4 → ℂ) (a v : V) (f : Test)
    (hd : Disjoined (p ++ (v,f) :: q)) (t : Finset (Fin 4)) :
    W (p ++ (a - ∑ μ ∈ t, s μ • d μ v,f) :: q) =
      W (p ++ (a,f) :: q) + ∑ μ ∈ t, s μ * W (p ++ (v,der μ f) :: q) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert μ t hm ih =>
    rw [Finset.sum_insert hm,Finset.sum_insert hm]
    have eq : a - (s μ • d μ v + ∑ i ∈ t, s i • d i v) =
        (-s μ) • d μ v + (a - ∑ i ∈ t, s i • d i v) := by
      rw [neg_smul]
      abel
    rw [eq,h.laws.linear_label p q _ _ _ f (relabel hd),h.derivative μ v p q f hd,ih,
      neg_mul_neg,add_left_comm]

theorem expand (h : Calc o W G d) (s : Fin 4 → ℂ) (D D' : V →ₗ[ℂ] V)
    (hd : Disjoined (p ++ w ++ q)) :
    ((spots (defect d D D' s) w).map fun z => W (p ++ z ++ q)).sum =
    ((spots (D ∘ₗ D' + D' ∘ₗ D) w).map fun z => W (p ++ z ++ q)).sum +
      ∑ μ, s μ * ((moves μ w).map fun z => W (p ++ z ++ q)).sum := by
  induction w generalizing p with
  | nil => simp [spots,moves]
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    have head : Disjoined (p ++ (v,f) :: (w ++ q)) := by simpa using hd
    have tail : Disjoined (p ++ [(v,f)] ++ w ++ q) := by simpa using hd
    have recEq := ih tail
    have first := field h s ((D ∘ₗ D' + D' ∘ₗ D) v) v f head Finset.univ
    simp only [List.append_assoc,List.nil_append,List.cons_append] at recEq
    simp only [spots,moves,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      List.append_assoc,List.cons_append,mul_add,Finset.sum_add_distrib]
    rw [recEq,defect,LinearMap.sub_apply,LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    rw [first,add_add_add_comm]

theorem zero (hv : Vanishes W M ⊤ D) (hl : LabelsIn M w) (hd : Disjoined (p ++ w ++ q)) :
    ((spots D w).map fun z => W (p ++ z ++ q)).sum = 0 := by
  induction w generalizing p with
  | nil => simp [spots]
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hl
    have first := hv p (w ++ q) v f h₁ (fun _ _ => trivial) (by simpa using hd)
    have rest := ih (p := p ++ [(v,f)]) h₂ (by simpa using hd)
    simp only [List.append_assoc,List.singleton_append] at rest
    simp only [spots,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      List.append_assoc,List.cons_append,first,zero_add]
    exact rest

omit [AddCommGroup V] [Module ℂ V] in
theorem moveOut (h : MoveLaw W) (hd : Disjoined (p ++ w ++ q)) (μ : Fin 4) :
    ((moves μ w).map fun z => W (p ++ z ++ q)).sum = -sides W p q w μ := by
  have t := h μ _ hd
  simp only [movesAppend,List.map_append,List.sum_append,List.map_map,Function.comp_def] at t
  apply eq_neg_of_add_eq_zero_left
  unfold sides
  rw [← add_assoc,add_comm _ ((moves μ p).map _).sum]
  exact t

/-- Both sides of the difference involve only fixed outside insertions. -/
theorem identity (h : Calc o W G d) (jk : DoubleFlux o W J D K D')
    (kj : DoubleFlux o W K D' J D) (cr : Cross o W D D') (s : Fin 4 → ℂ)
    (hd : Disjoined (p ++ w ++ q)) (hn : Nested χ ψ w (p ++ q)) :
    ((spots (defect d D D' s) w).map fun z => W (p ++ z ++ q)).sum =
      nested W J K χ ψ (p ++ w ++ q) + nested W K J χ ψ (p ++ w ++ q) -
        ∑ μ, s μ * sides W p q w μ := by
  rw [jk p w q χ ψ hd hn,kj p w q χ ψ hd hn,cr p w q hd,expand h s D D' hd]
  simp only [moveOut h.move hd,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

end A_Pass

open A_Pass in
theorem passNode : PassNode := by
  intro V _ _ o W G d M J K D D' s h approx jk kj cr hv p q v f _ _ hd
  obtain ⟨U,χ,ψ,ho,hu,hb,hχ,hψ⟩ := region hd
  have one : Disjoined (p ++ [(v,f)] ++ q) := by simpa using hd
  have hn : Nested χ ψ [(v,f)] (p ++ q) :=
    enclose hχ hψ (by simpa using hu)
  have eq := identity h jk kj cr s one hn
  suffices hz : ((spots (defect d D D' s) [(v,f)]).map fun z => W (p ++ z ++ q)).sum = 0 by
    simpa [spots] using hz
  rw [eq,sub_eq_zero]
  apply transfer (e := (v,f)) approx (slot.mp hd).2.1 ho hu
    ((shells hb hχ hψ J K).add (shells hb hχ hψ K J)) (derivatives hb s)
  intro w hw
  have dw := insertWord hb hw
  exact sub_eq_zero.mp ((identity h jk kj cr s dw (enclose hχ hψ hw.2.2)).symm.trans
    (zero hv hw.2.1 dw))

end
end TargetReconstruction.LowerAlgebra
