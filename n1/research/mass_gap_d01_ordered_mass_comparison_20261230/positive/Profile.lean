import OrderedMass.Assemble
import LatticeGap.Root

/-! Every derivative actually used in a lattice smear is controlled by a selected seminorm. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open GoT LatticeGap
variable {tr : Trajectory} {R : Renormalization tr} {i N n : ℕ}

theorem directions (γ : List (Fin 4)) :
    ∃ m : Fin γ.length → E4, (∀ j, ‖m j‖ = 1) ∧
      ∀ f : Test, profile γ f = SchwartzMap.iteratedPDeriv ℂ m f := by
  induction γ with
  | nil =>
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun f => rfl⟩
  | cons μ γ ih =>
    obtain ⟨m,hm,he⟩ := ih
    let v : E4 := EuclideanSpace.single (μ+1) (1:ℝ)
    refine ⟨Fin.cons v m,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [v]
      · simpa using hm k
    · intro f
      rw [SchwartzMap.iteratedPDeriv_succ_left]
      simp only [Fin.cons_zero, Fin.tail_cons, ← he]
      rfl

theorem profile_norm (γ : List (Fin 4)) (f : Test) (x : E4) :
    ‖profile γ f x‖ ≤ SchwartzMap.seminorm ℂ 0 γ.length f := by
  obtain ⟨m,hm,he⟩ := directions γ
  rw [he, SchwartzMap.iteratedPDeriv_eq_iteratedFDeriv]
  refine ((iteratedFDeriv ℝ γ.length f x).le_opNorm m).trans ?_
  simpa only [hm, Finset.prod_const_one, mul_one] using
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f γ.length x

theorem raw_zero : rawDim 0 = ⊥ := by
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro P ⟨l,hne,hl,_⟩
  exact False.elim (hne (List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_le_zero ((length_le_weight l).trans hl))))

theorem used_order {V : Label} {γ : List (Fin 4)}
    (hv : V ∈ Label.dim n) (hg : γ ∈ (R.ren i N V).support) : γ.length ≤ n := by
  have h := (R.ren_dim i N n V hv γ).1
  by_contra hc
  rw [show n - 2*γ.length = 0 by omega, raw_zero, Submodule.mem_bot] at h
  exact Finsupp.mem_support_iff.mp hg h

#print axioms PositiveMass.directions
#print axioms PositiveMass.profile_norm
#print axioms PositiveMass.raw_zero
#print axioms PositiveMass.used_order

end PositiveMass
end
