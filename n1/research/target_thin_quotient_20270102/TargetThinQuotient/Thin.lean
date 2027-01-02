import TargetThinQuotient.Tested

/-! The coefficient map need only be linear as a family of scalar readings. Each comparison is against actual lower words and a concrete residual polynomial. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable {D E : SumOf V} {s w : Word V} {κ : ℝ}
variable {P : Word V → Prop} {B : Type} [AddCommGroup B] [Module ℂ B]
    {T : B → SumOf V}
def linear (W : Word V → ℂ) (θ : Word V → Word V) (L : List (Word V))
    (T : B → SumOf V) : Prop :=
  (∀ x y, equal W θ L (T (x+y)) (T x ++ T y)) ∧
    ∀ c : ℂ, ∀ x, equal W θ L (T (c • x)) (scale c (T x))

def realizeMap (r : realizes W θ ρ) (h : linear W θ L T) :
    B →ₗ[ℂ] (Fin L.length → H) where
  toFun y := read ρ L (T y)
  map_add' x y := (read_eq r (h.1 x y)).trans (read_add ..)
  map_smul' c x := (read_eq r (h.2 c x)).trans (read_scale ..)

def residual (W : Word V → ℂ) (θ : Word V → Word V) (L : List (Word V))
    (P : Word V → Prop) (D : SumOf V) (κ : ℝ) : Prop :=
  ∃ Y R : SumOf V, uses P Y ∧ equal W θ L D (Y ++ R) ∧
    ∀ w ∈ L, osNorm W θ (extend R w) ≤ κ

theorem residual_bound (r : realizes W θ ρ) (h : residual W θ L P D κ)
    (p : 0 ≤ κ) : modulo (columnSpan ρ L P) (read ρ L D) κ := by
  obtain ⟨Y,R,b,t,v⟩ := h
  have l : legal L R := fun _ hw _ hx => t.2.1 _ hw _ (List.mem_append_right _ hx)
  refine ⟨_,read_mem ρ L b,?_⟩
  rw [read_eq r t,read_add,add_sub_cancel_left,pi_norm_le_iff_of_nonneg p]
  intro i
  rw [norm_read r l]
  exact v _ (L.get_mem i)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.linear
#print axioms TargetThinQuotient.realizeMap
#print axioms TargetThinQuotient.residual
#print axioms TargetThinQuotient.residual_bound
