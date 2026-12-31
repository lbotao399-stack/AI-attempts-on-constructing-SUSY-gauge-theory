import ChargeLimit.SpatialUnique
import ChargeLimit.FlowDecay
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! A single spatial time slice embeds the one-point compactified
momentum cone. This supplies continuity at every character, also
when a net of energies goes to infinity. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
open Topology

abbrev Momenta := {p : Fin 4 → ℝ // cone p}
abbrev CompactMomenta := OnePoint Momenta

lemma closed_cone : IsClosed {p : Fin 4 → ℝ | cone p} := by
  have hc : Continuous fun p : Fin 4 → ℝ => lorentzForm p p := by
    unfold lorentzForm
    fun_prop
  exact (isClosed_le (continuous_const (y:=(0:ℝ))) (continuous_apply 3)).inter
    (isClosed_le continuous_const hc)

def spectrumValue (w : X → ℂ) (q : CompactMomenta) : ℂ :=
  q.elim 0 fun p => w (freq p.val)

theorem Vanishing.continuous_value {w : X → ℂ} (h : Vanishing w) :
    Continuous (spectrumValue w) := by
  refine (OnePoint.continuous_iff _).mpr ⟨?_,?_⟩
  · rw [coclosedCompact_eq_cocompact,Metric.tendsto_nhds]
    intro ε he
    obtain ⟨B,hB⟩ := h.2 ε he
    let S := Icc (fun _ : Fin 4 => -B) (fun _ => B)
    have hc : IsCompact ((Subtype.val : Momenta → (Fin 4 → ℝ)) ⁻¹' S) :=
      closed_cone.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    filter_upwards [hc.compl_mem_cocompact] with p hp
    change dist (w (freq p.val)) 0 < ε
    rw [dist_zero_right]
    apply hB p.val p.property
    by_contra! hh
    have hv (i) := abs_le.mp ((p.property.component i).trans hh.le)
    exact hp ⟨fun i => (hv i).1,fun i => (hv i).2⟩
  · have hf : Continuous freq := by unfold freq; fun_prop
    exact h.1.continuous.comp (hf.comp continuous_subtype_val)

def observations (q : CompactMomenta) (a : Three) :=
  spectrumValue (heatSymbol (tick 1 + locate a)) q

lemma observe (p : Momenta) (a : Three) :
    observations (p : CompactMomenta) a = spatialPhase p.val 1 a :=
  phase_eq _ _ _

lemma visible (p : Momenta) :
    observations (p : CompactMomenta) ≠ observations OnePoint.infty := by
  intro he
  have hh : observations (p : CompactMomenta) 0 = 0 := congrFun he 0
  rw [observe,spatialPhase_zero] at hh
  exact ofReal_ne_zero.mpr (Real.exp_ne_zero _) hh

lemma observations_injective : Function.Injective observations := by
  intro p q
  induction p using OnePoint.rec <;> induction q using OnePoint.rec
  · exact fun _ => rfl
  · exact fun h => (visible _ h.symm).elim
  · exact fun h => (visible _ h).elim
  · rename_i p q
    intro h
    refine congrArg (fun r : Momenta => (r : CompactMomenta)) (Subtype.ext (phase_injective ?_))
    intro a
    rw [← observe,← observe,h]

theorem observations_embedding : IsEmbedding observations := by
  have hc : Continuous observations := continuous_pi fun a =>
    (heat_vanish (spatial_future one_pos a)).continuous_value
  exact (hc.isClosedEmbedding observations_injective).isEmbedding

end ChargeLimit.Heat
