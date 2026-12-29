import FluxWordCore

/-!
# Extending a pair of measured flux rows without choosing word representatives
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

def fluxPair (v : W →ₗ[ℂ] D) (A B : W →ₗ[ℂ] H) : Prop :=
  ∀ i j, ⟪A i,(v j:H)⟫_ℂ = ⟪(v i:H),B j⟫_ℂ

omit [CompleteSpace H] in
theorem flux_reverse (f : fluxPair v A B) : fluxPair v B A := by
  intro i j
  rw [← inner_conj_symm,← f,inner_conj_symm]

variable (h : wordGraph s v) (a : fluxBound s v A) (f : fluxPair v A B)

include h a f in
theorem flux_exists (x : D) :
    ∃ y : H, ∀ j, ⟪y,(v j:H)⟫_ℂ = ⟪(x:H),B j⟫_ℂ := by
  obtain ⟨p,c,d⟩ := h x
  obtain ⟨y,e⟩ := cauchySeq_tendsto_of_complete (flux_cauchy a c d)
  refine ⟨y,fun j => ?_⟩
  apply tendsto_nhds_unique (e.inner (𝕜 := ℂ) tendsto_const_nhds)
  exact (c.inner (𝕜 := ℂ) (tendsto_const_nhds (x := B j))).congr'
    (Eventually.of_forall fun n => (f (p n) j).symm)

def fluxLift : D →ₗ[ℂ] H where
  toFun x := (flux_exists h a f x).choose
  map_add' x y := by
    apply word_ext h
    intro j
    rw [(flux_exists h a f (x+y)).choose_spec j,Submodule.coe_add,inner_add_left,inner_add_left,
      (flux_exists h a f x).choose_spec j,(flux_exists h a f y).choose_spec j]
  map_smul' c x := by
    apply word_ext h
    intro j
    rw [(flux_exists h a f (c • x)).choose_spec j,Submodule.coe_smul,inner_smul_left,
      RingHom.id_apply,inner_smul_left,(flux_exists h a f x).choose_spec j]

theorem flux_entry (x : D) (j : W) :
    ⟪fluxLift h a f x,(v j:H)⟫_ℂ = ⟪(x:H),B j⟫_ℂ :=
  (flux_exists h a f x).choose_spec j

theorem flux_recovers (i : W) : fluxLift h a f (v i) = A i :=
  word_ext h fun j => (flux_entry h a f _ j).trans (f i j).symm

theorem flux_limit {p : ℕ → W} {x : D}
    (c : Tendsto (fun n => (v (p n) : H)) atTop (𝓝 (x:H)))
    (d : Tendsto (fun n => (s.energy (v (p n)) : H)) atTop (𝓝 (s.energy x : H))) :
    Tendsto (fun n => A (p n)) atTop (𝓝 (fluxLift h a f x)) := by
  obtain ⟨y,e⟩ := cauchySeq_tendsto_of_complete (flux_cauchy a c d)
  have he : y = fluxLift h a f x := by
    apply word_ext h
    intro j
    rw [flux_entry]
    apply tendsto_nhds_unique (e.inner (𝕜 := ℂ) tendsto_const_nhds)
    exact (c.inner (𝕜 := ℂ) (tendsto_const_nhds (x := B j))).congr'
      (Eventually.of_forall fun n => (f (p n) j).symm)
  rwa [← he]

#print axioms XuGap.EnergyUnits.flux_reverse
#print axioms XuGap.EnergyUnits.flux_exists
#print axioms XuGap.EnergyUnits.flux_entry
#print axioms XuGap.EnergyUnits.flux_recovers
#print axioms XuGap.EnergyUnits.flux_limit

end EnergyUnits
end XuGap
