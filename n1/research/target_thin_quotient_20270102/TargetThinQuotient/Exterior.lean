import TargetThinQuotient.Application

/-! Test a finite interior polynomial on one spectator and one arbitrary reflected bra. All conditions below are scalar word readings. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Paper TargetReconstruction TargetGenerationWords
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff
variable {V H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : Word V → ℂ} {θ : Word V → Word V} {ρ : Word V → H} {L : List (Word V)}
variable {D E : SumOf V} {s w : Word V} {κ : ℝ}
def legal (L : List (Word V)) (D : SumOf V) : Prop :=
  ∀ w ∈ L, ∀ t ∈ D, future (t.2 ++ w)

def extend (D : SumOf V) (w : Word V) : SumOf V :=
  D.map fun t => (t.1,t.2 ++ w)

def scalar (W : Word V → ℂ) (θ : Word V → Word V) (D : SumOf V)
    (w s : Word V) : ℂ :=
  (D.map fun t => t.1 * W (θ s ++ (t.2 ++ w))).sum

theorem inner_read (r : realizes W θ ρ) (d : legal L D) (i : Fin L.length)
    (p : future s) :
    ⟪ρ s,read ρ L D i⟫_ℂ = scalar W θ D (L.get i) s := by
  rw [read_apply,scalar]
  induction D with
  | nil => simp
  | cons t D ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,inner_add_right,inner_smul_right,
      r _ _ p (d _ (L.get_mem i) _ (List.mem_cons_self ..))]
    rw [ih (fun w hw _ ht => d _ hw _ (List.mem_cons_of_mem t ht))]

theorem norm_read (r : realizes W θ ρ) (d : legal L D) (i : Fin L.length) :
    ‖read ρ L D i‖ = osNorm W θ (extend D (L.get i)) := by
  have p : ∀ t ∈ extend D (L.get i), future t.2 := by
    simpa only [extend,List.forall_mem_map] using d _ (L.get_mem i)
  rw [measured r p,read_apply]
  simp only [vector,extend,List.map_map,Function.comp_def]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.legal
#print axioms TargetThinQuotient.extend
#print axioms TargetThinQuotient.scalar
#print axioms TargetThinQuotient.inner_read
#print axioms TargetThinQuotient.norm_read
