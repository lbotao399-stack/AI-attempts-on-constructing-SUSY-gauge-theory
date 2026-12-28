import ShortVacuum

/-! # Linear readings on the finite space of actual compressed subtractions -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem short_functionals (v : ℝ → E)
    (sep : ∀ x : E, (∀ L : Module.Dual ℂ E,
      Tendsto (fun t => L (v t)) atTop (𝓝 0) → L x = 0) → x = 0) :
    ∀ L : Module.Dual ℂ E, Tendsto (fun t => L (v t)) atTop (𝓝 0) := by
  let T : Submodule ℂ (Module.Dual ℂ E) :=
    { carrier := {L | Tendsto (fun t => L (v t)) atTop (𝓝 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun t => (x+y) (v t)) atTop (𝓝 0)
        change Tendsto (fun t => x (v t)) atTop (𝓝 0) at hx
        change Tendsto (fun t => y (v t)) atTop (𝓝 0) at hy
        simpa only [LinearMap.add_apply,add_zero] using hx.add hy
      smul_mem' := by
        intro c x hx
        change Tendsto (fun t => (c • x) (v t)) atTop (𝓝 0)
        change Tendsto (fun t => x (v t)) atTop (𝓝 0) at hx
        simpa only [LinearMap.smul_apply,smul_zero] using hx.const_smul c }
  have z : T.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    exact (Submodule.mem_bot ℂ).mpr (sep x ((Submodule.mem_dualCoannihilator x).mp hx))
  have all : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T),z,Submodule.dualAnnihilator_bot]
  intro L
  exact (show L ∈ T from by rw [all]; exact Submodule.mem_top)

variable {J : JointSpectrum H}

def shortRestrict (V : ℝ → H →L[ℂ] H) (K : Ici (1:ℝ)) := V K.val

def shortSpace (P : PointFamily m Λ) (q : Charges g P.grade)
    (U : Submodule ℂ (Ici (1:ℝ) → H →L[ℂ] H)) : Prop :=
  ∀ x : U, ∃ (p : Bool) (V : ℝ → H →L[ℂ] H), heatField P q p 0 V ∧ shortRestrict V = x.val

omit [CompleteSpace H] in
theorem short_restrict_linear :
    ∃ L : (ℝ → H →L[ℂ] H) →ₗ[ℂ] (Ici (1:ℝ) → H →L[ℂ] H),
      ∀ V, L V = shortRestrict V :=
  ⟨⟨⟨shortRestrict,fun _ _ => rfl⟩,fun _ _ => rfl⟩,fun _ => rfl⟩

theorem short_readings (loc : P.Local g q.positive hookTests)
    (hg : J.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → J.cut d = s.P d)
    (time : heatTime m J)
    (hm : heatMeasured J s.Ω (heatRegion (P.build g q.positive hookTests loc)) D3.measurementCost)
    {U : Submodule ℂ (Ici (1:ℝ) → H →L[ℂ] H)} [FiniteDimensional ℂ U]
    (hs : shortSpace P q U) (v : ℝ → U)
    (h : ∀ K, Tendsto (fun t => (v t).val K s.Ω) atTop (𝓝 0)) :
    ∀ L : Module.Dual ℂ U, Tendsto (fun t => L (v t)) atTop (𝓝 0) := by
  apply short_functionals
  intro x hx
  obtain ⟨_,V,hV,hx'⟩ := hs x
  have hv : ∀ K : ℝ, 1 ≤ K → V K s.Ω = 0 := by
    intro K hk
    let k : Ici (1:ℝ) := ⟨K,hk⟩
    let eval : U →ₗ[ℂ] H →L[ℂ] H := (LinearMap.proj k).comp U.subtype
    apply ext_inner_left ℂ
    intro u
    rw [inner_zero_right]
    let L := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H (s.Ω:H))
    have k₀ : Tendsto (fun t => L ((v t).val k)) atTop (𝓝 0) := by
      simpa only [inner_zero_right] using (tendsto_const_nhds (x:=u)).inner (𝕜:=ℂ) (h k)
    have e : ⟪u,x.val k s.Ω⟫_ℂ = 0 := hx (L.toLinearMap.comp eval) k₀
    rw [← hx'] at e
    exact e
  apply Subtype.ext
  rw [← hx']
  funext k
  exact short_separating loc hg cut time hm hV hv k.val (zero_lt_one.trans_le k.property)

#print axioms XuGap.EnergyUnits.short_functionals
#print axioms XuGap.EnergyUnits.short_restrict_linear
#print axioms XuGap.EnergyUnits.short_readings

end EnergyUnits
end XuGap
