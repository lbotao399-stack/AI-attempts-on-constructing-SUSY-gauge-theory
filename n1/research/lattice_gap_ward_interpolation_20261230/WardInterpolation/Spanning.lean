import MassLift.Six
import MassLift.Potential
import LatticeGap.FilledWeightSevenHalvesDictionary

/-! A normal form through doubled weight seven, in the classical quotient
of LatticeGap.Fields. The word order matters until classical evaluation. -/

noncomputable section
namespace WardWeights
open LatticeGap MassLift LatticeGap.FilledWeightSevenHalves
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

def currentLabel (q : CurrentIndex) : Label :=
  ⟨classicalZero.mkQ (currentRaw q), labelsUpTo_le 7 (Submodule.mem_map_of_mem (current_mem q))⟩

theorem currentLabel_mem (q : CurrentIndex) : currentLabel q ∈ Label.dim 7 :=
  Submodule.mem_map_of_mem (current_mem q)

abbrev Coeffs := Third × (CurrentIndex → ℂ)

def assemble : Coeffs →ₗ[ℂ] Label :=
  (Label.dim 6).subtype.comp (LinearMap.fst ℂ _ _) +
    (Fintype.linearCombination ℂ currentLabel).comp (LinearMap.snd ℂ _ _)

theorem assemble_apply (z : Coeffs) :
    assemble z = z.1.val + ∑ q, z.2 q • currentLabel q := by
  change z.1.val + Fintype.linearCombination ℂ currentLabel z.2 = _
  rw [Fintype.linearCombination_apply]

theorem assemble_mem (z : Coeffs) : assemble z ∈ Label.dim 7 := by
  rw [assemble_apply]
  exact add_mem (labelDim_mono (by decide : 6 ≤ 7) z.1.property)
    (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (currentLabel_mem q))

def hull : Submodule ℂ LatticeGap.Classical := LinearMap.range (labels.subtype.comp assemble)

theorem old_mem (α β : Fin 4) : classicalZero.mkQ (singletRaw α β) ∈ hull := by
  refine ⟨(⟨singlet α β, singlet_mem α β⟩, 0), ?_⟩
  rw [LinearMap.comp_apply, assemble_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rfl

theorem new_mem (q : CurrentIndex) : classicalZero.mkQ (currentRaw q) ∈ hull := by
  refine ⟨(0, Pi.single q 1), ?_⟩
  change labels.subtype ((0 : Label) +
    Fintype.linearCombination ℂ currentLabel (Pi.single q 1)) = _
  rw [zero_add, Fintype.linearCombination_apply_single, one_smul]
  rfl

/-- The trace retains the order of its two letters in the free algebra. -/
def traced (x y : Letter) : Raw := ∑ a : Fin 3, word [(x,a),(y,a)]

theorem project_two (x y : Letter) (a b : Fin 3) :
    twelve (word [(x,a),(y,b)]) = if a = b then (4 : ℂ) • traced x y else 0 := by
  rw [twelve_apply, equal_color]
  split_ifs with e
  · subst b
    let f := fun c : Fin 3 => FreeAlgebra.ι ℂ (x,c) * FreeAlgebra.ι ℂ (y,c)
    have h : f a + f (a+1) + f (a+1+1) = ∑ c, f c := by
      calc
        _ = ∑ c : Fin 3, f (a+c) := by
          rw [Fin.sum_univ_three, add_zero, add_assoc a, one_add_one_eq_two]
        _ = _ := Equiv.sum_comp (Equiv.addLeft a) f
    simp only [map_smul, traced, word, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, advance, ← smul_add]
    exact congrArg ((4 : ℂ) • ·) h
  · rw [map_zero, map_zero, add_zero, add_zero]

theorem class_equal {P Q : Raw} (e : ∀ Φ : Smooth, Φ.value P = Φ.value Q) :
    classicalZero.mkQ P = classicalZero.mkQ Q := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (Submodule.mem_iInf _).2 fun Φ => ?_
  change Φ.value (P - Q) = 0
  rw [map_sub, e, sub_self]

theorem move_curvature (ρ σ α : Fin 4) :
    classicalZero.mkQ (traced (.gluino [] α) (.curv [] ρ σ)) =
      classicalZero.mkQ (traced (.curv [] ρ σ) (.gluino [] α)) := by
  apply class_equal
  intro Φ
  simp only [traced, word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_sum, map_mul, Smooth.value, FreeAlgebra.lift_ι_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact (Algebra.commutes (R := ℂ) (Φ.curvature ρ σ 0 a) (Φ.factor (.gluino [] α,a))).symm

theorem flip_curvature (ρ σ α : Fin 4) :
    classicalZero.mkQ (traced (.curv [] ρ σ) (.gluino [] α)) =
      -classicalZero.mkQ (traced (.curv [] σ ρ) (.gluino [] α)) := by
  rw [← map_neg]
  apply class_equal
  intro Φ
  simp only [traced, word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_neg, map_sum, map_mul, Smooth.value,
    FreeAlgebra.lift_ι_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change algebraMap ℂ (Smooth.Grassmann Φ.size) (Φ.curvature ρ σ 0 a) * _ =
    -(algebraMap ℂ (Smooth.Grassmann Φ.size) (Φ.curvature σ ρ 0 a) * _)
  rw [← flux_value, ← flux_value Φ σ ρ, flux_flip Φ σ ρ, Complex.ofReal_neg,
    map_neg, neg_mul]

theorem mixed_mem (ρ σ α : Fin 4) :
    classicalZero.mkQ (traced (.curv [] ρ σ) (.gluino [] α)) ∈ hull := by
  rcases lt_trichotomy ρ σ with h | rfl | h
  · exact new_mem (⟨(ρ,σ), h⟩, α)
  · have e : (2 : ℂ) • classicalZero.mkQ (traced (.curv [] ρ ρ) (.gluino [] α)) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (flip_curvature ρ ρ α)
    rw [(smul_eq_zero.1 e).resolve_left (by norm_num)]
    exact zero_mem _
  · rw [flip_curvature]
    exact neg_mem (new_mem (⟨(σ,ρ), h⟩, α))

theorem traced_mem (x y : Letter) (h : x.weight + y.weight ≤ 7) :
    classicalZero.mkQ (traced x y) ∈ hull := by
  cases x <;> cases y <;> simp only [Letter.weight] at h
  · omega
  · rename_i ds ρ σ es α
    have hd : ds = [] := List.length_eq_zero_iff.1 (by omega)
    have he : es = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hd, he]
    exact mixed_mem ρ σ α
  · rename_i ds α es ρ σ
    have hd : ds = [] := List.length_eq_zero_iff.1 (by omega)
    have he : es = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hd, he, move_curvature]
    exact mixed_mem ρ σ α
  · rename_i ds α es β
    have hd : ds = [] := List.length_eq_zero_iff.1 (by omega)
    have he : es = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hd, he]
    exact old_mem α β

theorem projected_mem {P : Raw} (hp : P ∈ rawDim 7) :
    classicalZero.mkQ (twelve P) ∈ hull := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add, map_add]; exact add_mem hi hj
  | smul _ _ _ hi => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hi
  | mem x hx =>
    obtain ⟨w, hw, hn, rfl⟩ := hx
    match w, hw, hn with
    | [(x, a)], _, _ => simp [twelve_apply, four_singleton]
    | (x, a) :: (y, b) :: l, _, hn =>
      have hx := x.three_le
      have hy := y.three_le
      simp only [wordWeight, List.map_cons, List.sum_cons] at hn
      have he : l = [] := by
        cases l with
        | nil => rfl
        | cons p l =>
          have hz := p.1.three_le
          simp only [List.map_cons, List.sum_cons] at hn
          omega
      rw [he, project_two]
      split_ifs
      · rw [map_smul]
        exact Submodule.smul_mem _ _ (traced_mem x y (by omega))
      · simp

theorem invariant_mem {P : Raw} (hp : P ∈ polyDim 7) : classicalZero.mkQ P ∈ hull := by
  have h := projected_mem hp.1
  rw [twelve_invariant hp, map_smul] at h
  simpa only [inv_smul_smul₀ (by norm_num : (12 : ℂ) ≠ 0)] using
    Submodule.smul_mem hull (12 : ℂ)⁻¹ h

theorem assemble_onto (V : Label) (hV : V ∈ Label.dim 7) : ∃ z, assemble z = V := by
  obtain ⟨P, hp, he⟩ := (show V.val ∈ labelsUpTo 7 from hV)
  obtain ⟨z, hz⟩ := invariant_mem hp
  exact ⟨z, Subtype.ext (hz.trans he)⟩

end WardWeights
end
