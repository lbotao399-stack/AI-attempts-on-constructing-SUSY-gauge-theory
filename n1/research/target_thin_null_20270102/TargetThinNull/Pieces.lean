import TargetThinNull.Partial

/-! Each piece is a literal singleton. In particular its coefficient is not a separately tuned weight. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetReconstruction.Periodic.WordN TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℕ → ℝ}
  {T : ℕ → Word V → ℂ} {W : Word V → ℂ} {v : V} {U : Set Space}
  {l : ℕ} {g : Fin l → Test} {f : Test} {L : List (Word V)} {P : Word V → Prop}

def piece (v : V) (t : Test) : SumOf V := [(1,[(v,t)])]

def remainderRow (v : V) (f : Test) (g : Fin l → Test) : SumOf V :=
  (1,[(v,f)]) :: TargetThinQuotient.scale (-1)
    (List.ofFn fun i => piece v (g i)).flatten

theorem remainder_legal (v : V) (cp : IsCompact (closure U)) (ab : above U)
    (s : ∀ w ∈ L, safe U w) (b : tsupport f ⊆ U) (hg : ∀ j, tsupport (g j) ⊆ U) :
    legal L (remainderRow v f g) := by
  intro w hw t ht
  rcases List.mem_cons.mp ht with rfl|h
  · exact future_insert v cp ab (s w hw) b
  obtain ⟨u,h₁,rfl⟩ := List.mem_map.mp h
  obtain ⟨D,h₂,h₃⟩ := List.mem_flatten.mp h₁
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h₂
  obtain rfl := List.mem_singleton.mp h₃
  exact future_insert v cp ab (s w hw) (hg i)

omit [AddCommGroup V] [Module ℂ V] in
theorem remainder_read (v : V) (f : Test) (g : Fin l → Test) (W : Word V → ℂ)
    (q : Word V) :
    applySum W (extend (remainderRow v f g) q) =
      W ((v,f) :: q) - ∑ j, W ((v,g j) :: q) := by
  simp [applySum,extend,remainderRow,piece,TargetThinQuotient.scale,
    List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Finset.sum_neg_distrib,sub_eq_add_neg]

end
end TargetThinNull

#print axioms TargetThinNull.piece
#print axioms TargetThinNull.remainderRow
#print axioms TargetThinNull.remainder_legal
#print axioms TargetThinNull.remainder_read
