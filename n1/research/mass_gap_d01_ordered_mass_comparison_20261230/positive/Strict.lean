import PositiveMass.Radius
import LatticeGap.Final

/-! Strict positivity is free when existence is the target. The original witnesses can be kept. -/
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

def Strict (tr : Trajectory) : Prop := ∀ i N, 0 < tr.m i N

theorem arbitrarily_close (R : Renormalization tr) (hc : ∀ N, 0 < cap N) :
    ∃ (d : ℕ → ℝ) (s : Trajectory) (S : Renormalization s),
      (∀ N, 0 < d N ∧ d N < cap N) ∧ (∀ i N, s.m i N = tr.m i N + d N) ∧
      massless s = massless tr ∧ Strict s ∧ S.ren = R.ren ∧
      Uniform (Xi.corrA S) (Xi.corrA R) := by
  obtain ⟨e,he,hu⟩ := radius R hc
  exact ⟨e.d,e.add,e.fields R,fun N => ⟨e.positive N,he N⟩,e.mass,e.erase,e.pos,rfl,
    hu e (fun _ => le_rfl)⟩

theorem same_vacua (h : IsLatticeLimit R v) (hc : ∀ N, 0 < cap N) :
    ∃ (s : Trajectory) (S : Renormalization s), Strict s ∧ massless s = massless tr ∧
      S.ren = R.ren ∧
      (∃ d : ℕ → ℝ, (∀ N, 0 < d N ∧ d N < cap N) ∧ ∀ i N, s.m i N = tr.m i N + d N) ∧
      IsLatticeLimit S v := by
  obtain ⟨d,s,S,hd,hm,he,hp,hr,hu⟩ := arbitrarily_close R hc
  exact ⟨s,S,hp,he,hr,⟨d,hd,hm⟩,hu.corr.lattice h⟩

theorem from_massless (h₀ : tr.Massless) (h : IsLatticeLimit R v) (hc : ∀ N, 0 < cap N) :
    ∃ (s : Trajectory) (S : Renormalization s),
      common s cap ∧ massless s = massless tr ∧ S.ren = R.ren ∧ IsLatticeLimit S v := by
  obtain ⟨s,S,_,he,hr,⟨d,hd,hm⟩,hv⟩ := same_vacua h hc
  exact ⟨s,S,⟨d,hd,fun i N => by rw [hm,h₀ i N,zero_add]⟩,he,hr,hv⟩

def StrictFinal : Prop :=
  ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua), Strict tr ∧ IsLatticeLimit R v ∧
    ∀ᵐ l ∂v.μ, LatticeGap.Good (v.T l)

theorem strict_final : LatticeGap.Final ↔ StrictFinal := by
  constructor
  · rintro ⟨_,R,v,h,hg⟩
    obtain ⟨s,S,hp,_,_,_,hv⟩ := same_vacua h (cap := fun _ => 1) (fun _ => zero_lt_one)
    exact ⟨s,S,v,hp,hv,hg⟩
  · rintro ⟨tr,R,v,_,h,hg⟩
    exact ⟨tr,R,v,h,hg⟩

#print axioms PositiveMass.Strict
#print axioms PositiveMass.arbitrarily_close
#print axioms PositiveMass.same_vacua
#print axioms PositiveMass.from_massless
#print axioms PositiveMass.StrictFinal
#print axioms PositiveMass.strict_final

end PositiveMass
end
