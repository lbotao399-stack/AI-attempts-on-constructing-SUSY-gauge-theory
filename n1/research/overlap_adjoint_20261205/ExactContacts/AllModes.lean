import ExactContacts.Extract

/-!
# A nonzero pure ordered word resolves the full kernel

For any length, evaluation at the inserted slots is an isomorphism.
There is no opposite-chirality kernel and no undetected zero mode.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

variable {D G : Op n} {l : List (Slot n)}

def restrictModes (D : Op n) (l : List (Slot n)) :
    LinearMap.ker D.mulVecLin →ₗ[ℂ] (↥l.toFinset → ℂ) where
  toFun z i := z.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [NeZero n]
variable (h : GW D G) (p : Pure G l) (a : gaussian (charge * D) (stack l) ≠ 0)
include h a

theorem modes_injective : Function.Injective (restrictModes D l) := by
  intro x y e
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine detects h a (z := x.val - y.val) ?_ ?_
  · rw [Matrix.mulVec_sub,show D *ᵥ x.val = 0 from x.property,
      show D *ᵥ y.val = 0 from y.property,sub_zero]
  intro i j
  exact sub_eq_zero.mpr (congrFun e ⟨i,List.mem_toFinset.mpr j⟩)

include p

theorem interpolate (f : ↥l.toFinset → ℂ) :
    ∃ z : LinearMap.ker D.mulVecLin, G *ᵥ z.val = z.val ∧ restrictModes D l z = f := by
  have t : ∀ i : ↥l.toFinset, ∃ z : LinearMap.ker D.mulVecLin,
      G *ᵥ z.val = z.val ∧ restrictModes D l z = unitRow i := by
    intro i
    obtain ⟨v,u,w,y,r⟩ := isolate h p a (List.mem_toFinset.mp i.property)
    refine ⟨⟨(v i.val)⁻¹ • v,show D *ᵥ ((v i.val)⁻¹ • v) = 0 by
      rw [Matrix.mulVec_smul,u,smul_zero]⟩,?_,?_⟩
    · exact (Matrix.mulVec_smul _ _ _).trans (congrArg ((v i.val)⁻¹ • ·) w)
    funext j
    change (v i.val)⁻¹ * v j.val = (Pi.single i (1 : ℂ) : ↥l.toFinset → ℂ) j
    rw [Pi.single_apply]
    split
    · next e => subst j; exact inv_mul_cancel₀ y
    · next e => rw [r j.val (List.mem_toFinset.mp j.property) (fun b => e (Subtype.ext b)),mul_zero]
  choose v u e using t
  refine ⟨∑ i, f i • v i,?_,?_⟩
  · change G.mulVecLin _ = _
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
      show ∀ i, G.mulVecLin (v i).val = (v i).val from u]
  rw [map_sum]
  simpa only [map_smul,e] using unit_expand f

theorem all_fixed (z : Test (Slot n)) (k : D *ᵥ z = 0) : G *ᵥ z = z := by
  obtain ⟨y,b,c⟩ := interpolate h p a (restrictModes D l ⟨z,k⟩)
  have e := congrArg Subtype.val (modes_injective h a c)
  change y.val = z at e
  rwa [e] at b

def evaluation : LinearMap.ker D.mulVecLin ≃ₗ[ℂ] (↥l.toFinset → ℂ) :=
  LinearEquiv.ofBijective (restrictModes D l)
    ⟨modes_injective h a,fun f => (interpolate h p a f).imp (fun _ m => m.2)⟩

theorem exact_count : Module.finrank ℂ (LinearMap.ker D.mulVecLin) = l.length := by
  have t := (evaluation h p a).finrank_eq
  rw [Module.finrank_pi,Fintype.card_coe,List.toFinset_card_of_nodup
    (stack_nodup (fun z => a (by rw [z,map_zero])))] at t
  exact t

end ExactContacts.Marked
