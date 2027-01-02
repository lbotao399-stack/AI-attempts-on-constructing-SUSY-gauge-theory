import TargetThinQuotient.Norm

/-! A simultaneous word reading is a vector in the finite product with its supremum norm. Its ith component is the vector for the ith exterior word. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
def batch (ρ : Word V → H) (L : List (Word V)) (w : Word V) : Fin L.length → H :=
  fun i => ρ (w ++ L.get i)

def read (ρ : Word V → H) (L : List (Word V)) (E : SumOf V) : Fin L.length → H :=
  (E.map fun t => t.1 • batch ρ L t.2).sum

theorem read_apply (ρ : Word V → H) (L : List (Word V)) (E : SumOf V) (i : Fin L.length) :
    read ρ L E i = (E.map fun t => t.1 • ρ (t.2 ++ L.get i)).sum := by
  induction E with
  | nil => rfl
  | cons t R ih =>
    change (t.1 • batch ρ L t.2 + read ρ L R) i = _
    rw [Pi.add_apply,ih,List.map_cons,List.sum_cons]
    rfl

theorem error_eq (ρ : Word V → H) (L : List (Word V)) (x : V × Test)
    (E : SumOf V) (i : Fin L.length) :
    vector ρ (error x E (L.get i)) = (batch ρ L [x] - read ρ L E) i := by
  rw [Pi.sub_apply,read_apply]
  simp only [vector,error,List.map_cons,List.sum_cons,one_smul,List.map_map,
    Function.comp_def,neg_smul,batch,List.singleton_append,sub_eq_add_neg]
  congr 1
  induction E with
  | nil => simp
  | cons x E ih => simp only [List.map_cons,List.sum_cons,ih,neg_add]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.batch
#print axioms TargetThinQuotient.read
#print axioms TargetThinQuotient.read_apply
#print axioms TargetThinQuotient.error_eq
