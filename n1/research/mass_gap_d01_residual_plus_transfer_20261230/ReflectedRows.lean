import MassLift.Masks

/-! Reflection conjugates all deletion coefficients, including with cutoff-dependent changes. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

structure ConjugatePair (x y : ℕ → ℂ) : Prop where
  b : LateBound x
  drift : Tendsto (fun i => y i - star (x i)) atTop (𝓝 0)

variable {x y z t : ℕ → ℂ}

theorem ConjugatePair.const (a : ℂ) :
    ConjugatePair (fun _ => a) (fun _ => star a) :=
  ⟨⟨‖a‖,Eventually.of_forall fun _ => le_rfl⟩,by simp only [sub_self]; exact tendsto_const_nhds⟩

theorem LateBound.conjugate (h : LateBound x) : LateBound (fun N => star (x N)) := by
  simpa only [LateBound,norm_star] using h

theorem ConjugatePair.mul (h : ConjugatePair x y) (k : ConjugatePair z t) :
    ConjugatePair (fun N => x N * z N) (fun N => y N * t N) := by
  refine ⟨h.b.mul k.b,?_⟩
  have e := (h.drift.mul k.drift).add
    ((h.drift.zero_mul_isBoundedUnder_le (g := fun i => star (z i)) k.b.conjugate).add
      (k.drift.zero_mul_isBoundedUnder_le (g := fun i => star (x i)) h.b.conjugate))
  rw [zero_mul,zero_add,zero_add] at e
  apply e.congr'
  exact Eventually.of_forall fun N => by dsimp only; rw [star_mul]; ring

theorem ConjugatePair.neg (h : ConjugatePair x y) :
    ConjugatePair (fun N => -x N) (fun N => -y N) := by
  simpa using (ConjugatePair.const (-1)).mul h

theorem deletion_rows (e : ℕ → Mark → ℂ) (σ : Mark → Mark)
    (w : Word) (h : ∀ p ∈ w, ConjugatePair (fun N => e N p) (fun N => e N (σ p)))
    (b : Mask w) :
    ConjugatePair (fun N => deletion (e N) w b) (fun N => deletion (e N ∘ σ) w b) := by
  induction w with
  | nil => simpa [deletion] using ConjugatePair.const 1
  | cons p w ih =>
    have t := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) (fun i => b i.succ)
    cases hb : b (0 : Fin (w.length+1)) with
    | true => simpa only [deletion,hb,if_true] using t
    | false => simpa only [deletion,hb,Bool.false_eq_true,if_false,Function.comp_apply]
        using (h p (List.mem_cons_self)).neg.mul t

theorem expand_refl (θ : Fin 4 → Label → Label) (μ : Fin 4) (e : Mark → ℂ)
    (w : Word) (F : Word → ℂ) :
    expandWord e (reflW θ μ w) F =
      expandWord (e ∘ reflM θ μ) w (fun u => F (reflW θ μ u)) := by
  have r (p : Mark) (v : Word) :
      reflW θ μ (p :: v) = reflW θ μ v ++ [reflM θ μ p] := by
    simp [reflW]
  induction w generalizing F with
  | nil => simp [reflW,expand_nil]
  | cons p w ih =>
    rw [r,expand_append,ih,expand_cons]
    simp only [expand_cons,expand_nil,r,List.append_nil,Function.comp_apply]
    simp only [expandWord,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring

#print axioms MassLift.ConjugatePair
#print axioms MassLift.ConjugatePair.const
#print axioms MassLift.LateBound.conjugate
#print axioms MassLift.ConjugatePair.mul
#print axioms MassLift.ConjugatePair.neg
#print axioms MassLift.deletion_rows
#print axioms MassLift.expand_refl

end MassLift
end
