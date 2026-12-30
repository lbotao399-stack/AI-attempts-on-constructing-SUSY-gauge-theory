import MassLift.FiniteTests

/-! Recover both coefficient matrices in just the physical direction. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}

def Solves (R : Renormalization tr) (X : Auxiliary P) (s : Selection P.R) (y : Coords) : Prop :=
  (∀ᶠ t in stages, Function.Bijective (table R s.p s.c t) ∧
    table R s.p s.c t (chart (running R X s.p s.c t)) = desired X s.p s.c t) ∧
    Tendsto (running R X s.p s.c) stages (𝓝 y)

def Directions (X : Auxiliary P) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ s : Selection P.R,
    Solves P.R X s (chart.symm (c • plusName)) ∧
    Solves (atZero X) X s (chart.symm (c • plusName))

theorem source_from_solve {y : Coords} (h : Solves P.R X s y) (j : Probe) :
    Tendsto (fun t : Indices => source X (s.p t.1) (s.c t.2) j)
      stages (𝓝 (detector s j (chart y))) := by
  let F (t : Indices) := back P.R (s.p t.1) (s.c t.2) j ∘ₗ (Label.dim 6).subtype
  refine (read_limit basis F (detector s j) (fun V => tested s j V.val) h.2).congr' ?_
  filter_upwards [h.1] with t ht
  exact back_goal _ _ _ ht.2 j

theorem zero_from_sample {y : Coords} (h : Solves P.R X s y)
    (o : Ordinary X s) (a : Sampled X) : Solves (atZero X) X s y := by
  obtain ⟨I,-,hi,hj⟩ := a s
  let F (t : Indices) (j : ↥I) := back (atZero X) (s.p t.1) (s.c t.2)
    j.val ∘ₗ (Label.dim 6).subtype
  let L (j : ↥I) := detector s j.val
  have sep : ∀ V, (∀ j, L j V = 0) → V = 0 :=
    fun V hV => hi V (fun j hmem => hV ⟨j,hmem⟩)
  have tend (j : ↥I) :
      Tendsto (fun t : Indices => source0 X (s.p t.1) (s.c t.2) j.val)
        stages (𝓝 (L j (chart y))) := by
    simpa only [sub_add_cancel,zero_add] using
      (tiny_stages.1 (hj j j.property)).add (source_from_solve h j)
  obtain ⟨sol,w,hw,hw'⟩ := recover_solution (atZero X) X s.p s.c F L
    (fun j V => measured0 o j V) sep
    (b := fun t j => source0 X (s.p t.1) (s.c t.2) j.val)
    (u := fun j => L j (chart y)) tend
    (fun t V hv j => back_kernel (atZero X) _ _ V hv j)
    (fun t V hv j => zero_back _ _ j V hv)
  have e : w = y := chart.injective (sub_eq_zero.1 (sep _ fun j =>
    by rw [map_sub,hw' j,sub_self]))
  exact ⟨sol,e ▸ hw⟩

theorem both_directions (fr : FieldNodes.FreeLimit P E) (c : CarriesPlus X)
    (o : ∀ s, Ordinary X s) (a : Sampled X) : Directions X := by
  obtain ⟨z,hz,h⟩ := positive_solution fr c
  exact ⟨z,hz,fun s => ⟨h s,zero_from_sample (h s) (o s) a⟩⟩

#print axioms MassLift.Solves
#print axioms MassLift.Directions
#print axioms MassLift.source_from_solve
#print axioms MassLift.zero_from_sample
#print axioms MassLift.both_directions

end MassLift
end
