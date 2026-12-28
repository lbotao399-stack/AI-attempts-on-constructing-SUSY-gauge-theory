import LocalBounds.ShellSection
/-! Split finite coefficient vectors modulo those combinations
which tend to zero at short distance. No independence, boundedness
or nonzero leading value is assumed of the given Wilson functions. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {c : Fin n → ℝ → ℂ} {a b : Fin n → ℂ}
    {X Y : Fin n → V} {P : Separated I V}

def Compose.wilsonTrace (c : Fin n → ℝ → ℂ) : (Fin n → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun a t := ∑ k, c k t * a k
  map_add' := by intro a b; funext t; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intro r a; funext t; simp [Finset.mul_sum,mul_left_comm r]

theorem Compose.wilson_trace_apply (c : Fin n → ℝ → ℂ) (a : Fin n → ℂ) (t : ℝ) :
    wilsonTrace c a t = ∑ i, c i t * a i := rfl

def Compose.vanishingRows (c : Fin n → ℝ → ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {a | Tendsto (wilsonTrace c a) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (wilsonTrace c 0) atTop (𝓝 0)
    rw [map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    change Tendsto (wilsonTrace c a) atTop (𝓝 0) at ha
    change Tendsto (wilsonTrace c b) atTop (𝓝 0) at hb
    simpa only [map_add,zero_add,Set.mem_setOf] using ha.add hb
  smul_mem' := by
    intro r a ha
    change Tendsto (wilsonTrace c a) atTop (𝓝 0) at ha
    simpa only [map_smul,smul_zero,Set.mem_setOf] using ha.const_smul r

theorem Compose.wilson_section (c : Fin n → ℝ → ℂ) :
    ∃ S : ((Fin n → ℂ) ⧸ vanishingRows c) →ₗ[ℂ] (Fin n → ℂ),
      ∀ w, (vanishingRows c).mkQ (S w) = w := by
  obtain ⟨S,h⟩ := (vanishingRows c).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (vanishingRows c).mkQ_surjective)
  exact ⟨S,fun w => DFunLike.congr_fun h w⟩

def Compose.reduceRow (c : Fin n → ℝ → ℂ) : Module.End ℂ (Fin n → ℂ) :=
  (wilson_section c).choose.comp (vanishingRows c).mkQ

theorem Compose.reduce_small (c : Fin n → ℝ → ℂ) (a : Fin n → ℂ) :
    Tendsto (fun t => wilsonTrace c a t - wilsonTrace c (reduceRow c a) t)
      atTop (𝓝 0) := by
  have h : a - reduceRow c a ∈ vanishingRows c := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,
      reduceRow,LinearMap.comp_apply,(wilson_section c).choose_spec,sub_self]
  change Tendsto (wilsonTrace c (a - reduceRow c a)) atTop (𝓝 0) at h
  rw [map_sub] at h
  exact h

theorem Compose.reduce_equal (h : Tendsto (fun t => wilsonTrace c a t - wilsonTrace c b t)
    atTop (𝓝 0)) : reduceRow c a = reduceRow c b := by
  have e : a - b ∈ vanishingRows c := by
    change Tendsto (wilsonTrace c (a-b)) atTop (𝓝 0)
    rw [map_sub]
    exact h
  have q := (Submodule.Quotient.mk_eq_zero (vanishingRows c)).mpr e
  rw [← Submodule.mkQ_apply,map_sub,sub_eq_zero] at q
  rw [reduceRow,LinearMap.comp_apply,LinearMap.comp_apply,q]

#print axioms XuGap.Compose.wilson_trace_apply
#print axioms XuGap.Compose.wilson_section
#print axioms XuGap.Compose.reduce_small
#print axioms XuGap.Compose.reduce_equal
end XuGap
