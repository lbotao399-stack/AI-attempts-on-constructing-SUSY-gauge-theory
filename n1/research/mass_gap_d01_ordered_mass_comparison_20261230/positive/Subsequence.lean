import PositiveMass.Strict

/-! Choose on the original trajectory after a subsequence is given, without changing the selected indices. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}
variable {cap : ℕ → ℝ}
open MeasureTheory

def Bump.sub (e : Bump tr) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
    Bump (tr.sub p c hp hc) where
  d N := e.d (c N)
  positive N := e.positive (c N)
  small i j := (e.small (p i) j).comp hc.tendsto_atTop

def on_sub (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c)
    (R : Renormalization (tr.sub p c hp hc)) (N : ℕ) (u : ℝ) : Prop :=
  ∀ j ≤ N, c j = N → incrementOK R j u

theorem sub_near (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c)
    (R : Renormalization (tr.sub p c hp hc)) (N : ℕ) :
    ∀ᶠ u in 𝓝 (0:ℝ), on_sub p c hp hc R N u :=
  (Set.finite_Iic N).eventually_all.mpr fun j _ =>
    (increments_near R j).mono fun _ h _ => h

theorem sub_radius (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c)
    (R : Renormalization (tr.sub p c hp hc)) (h : ∀ N, 0 < cap N) :
    ∃ e : Bump tr, (∀ N, e.d N < cap N) ∧
      Uniform (Xi.corrA ((e.sub p c hp hc).fields R)) (Xi.corrA R) := by
  obtain ⟨e,he,ha⟩ := radius_of_conditions tr h (sub_near p c hp hc R)
  exact ⟨e,he,bump_uniform (R := R) (e := e.sub p c hp hc) fun j =>
    ha (c j) _ (e.positive (c j)).le le_rfl j (hc.id_le j) rfl⟩

def succeeds (tr : Trajectory) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c)
    (R : Renormalization (tr.sub p c hp hc)) (v : Vacua), IsLatticeLimit R v ∧
    ∀ᵐ l ∂v.μ, LatticeGap.Good (v.T l)

theorem before_selection (tr : Trajectory) (h : ∀ N, 0 < cap N) :
    ∃ e : Bump tr, (∀ N, e.d N < cap N) ∧ (succeeds tr → succeeds e.add) := by
  by_cases hs : succeeds tr
  · obtain ⟨p,c,hp,hc,R,v,hr,hg⟩ := hs
    obtain ⟨e,he,hu⟩ := sub_radius p c hp hc R h
    exact ⟨e,he,fun _ => ⟨p,c,hp,hc,(e.sub p c hp hc).fields R,v,hu.corr.lattice hr,hg⟩⟩
  · obtain ⟨e,he,_⟩ := radius_of_conditions tr h (A := fun _ _ => True)
      (fun _ => Eventually.of_forall fun _ => trivial)
    exact ⟨e,he,fun h' => (hs h').elim⟩

#print axioms PositiveMass.Bump.sub
#print axioms PositiveMass.on_sub
#print axioms PositiveMass.sub_near
#print axioms PositiveMass.sub_radius
#print axioms PositiveMass.succeeds
#print axioms PositiveMass.before_selection

end PositiveMass
end
