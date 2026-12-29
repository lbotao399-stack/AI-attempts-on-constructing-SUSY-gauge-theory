import FluxCompletion

/-!
# Weak time translation on word pairs forces smooth charge images
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

variable (h : wordGraph s v) (a : fluxBound s v A) (b : fluxBound s v B)
    (f : fluxPair v A B)

def fluxTime (s : Sector D) (v : W →ₗ[ℂ] D) (A B : W →ₗ[ℂ] H) : Prop :=
  ∀ i j, ⟪A i,(s.energy (v j):H)⟫_ℂ = ⟪(s.energy (v i):H),B j⟫_ℂ

theorem time_reverse (t : fluxTime s v A B) : fluxTime s v B A := by
  intro i j
  rw [← inner_conj_symm,← t,inner_conj_symm]

theorem flux_adjoint (x y : D) :
    ⟪fluxLift h a f x,(y:H)⟫_ℂ = ⟪(x:H),fluxLift h b (flux_reverse f) y⟫_ℂ := by
  obtain ⟨p,c,d⟩ := h y
  have k := flux_limit h b (flux_reverse f) c d
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) c) ?_
  exact ((tendsto_const_nhds (x := (x:H))).inner (𝕜 := ℂ) k).congr'
    (Eventually.of_forall fun n => (flux_entry h a f x (p n)).symm)

variable (t : fluxTime s v A B)

include t in
theorem flux_time (x y : D) :
    ⟪fluxLift h a f x,(s.energy y:H)⟫_ℂ =
      ⟪(s.energy x:H),fluxLift h b (flux_reverse f) y⟫_ℂ := by
  obtain ⟨p,c,d⟩ := h x
  obtain ⟨l,r,u⟩ := h y
  have k := flux_limit h a f c d
  have j := flux_limit h b (flux_reverse f) r u
  refine tendsto_nhds_unique (k.inner (𝕜 := ℂ) u) ?_
  exact (d.inner (𝕜 := ℂ) j).congr' (Eventually.of_forall fun n => (t (p n) (l n)).symm)

include b t in
theorem flux_smooth (x : D) : fluxLift h a f x ∈ D := by
  apply energy_weak_smooth s _ _ x
  intro u w
  rw [flux_adjoint h a b f,flux_time h a b f t]

def fluxAction : Module.End ℂ D :=
  (fluxLift h a f).codRestrict D (flux_smooth h a b f t)

theorem flux_pair_action : CoreAdjoint (fluxAction h a b f t)
    (fluxAction h b a (flux_reverse f) (time_reverse t)) :=
  fun x y => flux_adjoint h a b f x y

def fluxOp : Ops D :=
  ⟨fluxAction h a b f t,_,flux_pair_action h a b f t⟩

theorem flux_value (i : W) : ((fluxOp h a b f t).act (v i) : H) = A i :=
  flux_recovers h a f i

theorem flux_reflected (i : W) : ((fluxOp h a b f t).dagger.act (v i) : H) = B i := by
  have eq : (fluxOp h a b f t).dagger.act = fluxAction h b a (flux_reverse f) (time_reverse t) :=
    (fluxOp h a b f t).pair.unique (flux_pair_action h a b f t)
  rw [eq]
  exact flux_recovers h b (flux_reverse f) i

#print axioms XuGap.EnergyUnits.time_reverse
#print axioms XuGap.EnergyUnits.flux_adjoint
#print axioms XuGap.EnergyUnits.flux_time
#print axioms XuGap.EnergyUnits.flux_smooth
#print axioms XuGap.EnergyUnits.flux_pair_action
#print axioms XuGap.EnergyUnits.flux_value
#print axioms XuGap.EnergyUnits.flux_reflected

end EnergyUnits
end XuGap
