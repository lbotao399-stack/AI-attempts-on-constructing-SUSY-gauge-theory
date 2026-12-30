import MassLift.Recover
import MassLift.Source
import MassLift.Separation

/-! Recover the running coordinates of the measured bilinear. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {P : Programme} {X : Auxiliary P}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
open LatticeDag.FieldNodes Module
variable {E : Euclid P}

abbrev Coords := Fin (finrank ℂ Third) → ℂ

def basis : Basis (Fin (finrank ℂ Third)) ℂ Third := Module.finBasis ℂ Third

def chart : Coords ≃ₗ[ℂ] Third := basis.equivFun.symm

abbrev Indices := ℕ × ℕ

def table (R : Renormalization tr) (p c : ℕ → ℕ) (t : Indices) : Module.End ℂ Third :=
  leading R (p t.1) (c t.2)

def desired (X : Auxiliary P) (p c : ℕ → ℕ) (t : Indices) : Third :=
  goal X (p t.1) (c t.2)

/-- The solution can be assigned arbitrarily where the map is singular.
Every use proves eventual bijectivity in the ordered filter. -/
def running (R : Renormalization tr) (X : Auxiliary P) (p c : ℕ → ℕ)
    (t : Indices) : Coords :=
  chart.symm (Function.invFun (table R p c t) (desired X p c t))

theorem recover_solution {J : Type*}
    (R : Renormalization tr) (X : Auxiliary P) (p c : ℕ → ℕ)
    (A : Indices → J → Third →ₗ[ℂ] ℂ) (L : J → Third →ₗ[ℂ] ℂ)
    (h : ∀ j V, Tendsto (fun t => A t j V) stages (𝓝 (L j V)))
    (sep : ∀ V, (∀ j, L j V = 0) → V = 0)
    {b : Indices → J → ℂ} {u : J → ℂ} (hb : ∀ j, Tendsto (fun t => b t j) stages (𝓝 (u j)))
    (ker : ∀ t V, table R p c t V = 0 → ∀ j, A t j V = 0)
    (equal : ∀ t V, table R p c t V = desired X p c t → ∀ j, A t j V = b t j) :
    (∀ᶠ t in stages, Function.Bijective (table R p c t) ∧
      table R p c t (chart (running R X p c t)) = desired X p c t) ∧
    ∃ y : Coords, Tendsto (running R X p c) stages (𝓝 y) ∧ ∀ j, L j (chart y) = u j := by
  letI := stages_inhabited
  obtain ⟨x,y,hx,hy,he⟩ :=
    recover basis A L h sep (b := b) (u := u) hb (table R p c) (desired X p c) ker equal
  have sol : ∀ᶠ t in stages, Function.Bijective (table R p c t) ∧
      table R p c t (chart (running R X p c t)) = desired X p c t := by
    filter_upwards [he] with t ht
    refine ⟨ht.1, ?_⟩
    rw [running, chart.apply_symm_apply]
    exact Function.rightInverse_invFun ht.1.2 _
  refine ⟨sol,y,hx.congr' ?_,hy⟩
  filter_upwards [he,sol] with t ht hs
  exact chart.injective (ht.1.1 (ht.2.trans hs.2.symm))

theorem positive_solution (fr : FreeLimit P E) (h : CarriesPlus X) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ s : Selection P.R,
      (∀ᶠ t in stages, Function.Bijective (table P.R s.p s.c t) ∧
        table P.R s.p s.c t (chart (running P.R X s.p s.c t)) = desired X s.p s.c t) ∧
      Tendsto (running P.R X s.p s.c) stages (𝓝 (chart.symm (z • plusName))) := by
  obtain ⟨z,hz,hs⟩ := source_direction h
  refine ⟨z,hz,fun s => ?_⟩
  let A (t : Indices) (j : Probe) := (back P.R (s.p t.1) (s.c t.2) j) ∘ₗ (Label.dim 6).subtype
  obtain ⟨sol,y,hy,hj⟩ := recover_solution P.R X s.p s.c A (detector s)
    (fun j V => tested s j V.val) (separates fr s)
    (b := fun t => source X (s.p t.1) (s.c t.2)) (u := fun j => detector s j (z • plusName))
    (fun j => source_limit s (hs j))
    (fun t V hv j => back_kernel P.R _ _ V hv j)
    (fun t V hv j => back_goal _ _ V hv j)
  have e : chart y = z • plusName :=
    sub_eq_zero.1 (separates fr s _ fun j => by rw [map_sub, hj j, sub_self])
  rw [← e, chart.symm_apply_apply]
  exact ⟨sol,hy⟩

#print axioms MassLift.Coords
#print axioms MassLift.basis
#print axioms MassLift.chart
#print axioms MassLift.Indices
#print axioms MassLift.table
#print axioms MassLift.desired
#print axioms MassLift.running
#print axioms MassLift.recover_solution
#print axioms MassLift.positive_solution

end MassLift
end
