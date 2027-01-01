import SelectedVacua.Persistence

/-! Specify the trajectory and magnetic model at the coupling in question. The general branch fixes everything except the residual mass. The exact branch fixes the full trajectory. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy MagneticVacuum
variable {tr : Trajectory} {P : Programme} {X : Xi.Auxiliary P} {zero : Bool}

def Carries (tr : Trajectory) (zero : Bool) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) (P : Programme) (X : Xi.Auxiliary P),
    massless P.tr = massless (tr.sub p c hp hc) ∧ (zero = true → P.tr.Massless) ∧
    Energy.Choice P.tr ∧ Family X

def OnAxes (tr : Trajectory) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c)
    (R : Renormalization (tr.sub p c hp hc)) (v : Vacua) (ξ : ℂ),
    Constructed R v ξ

theorem same_tr (z : tr.Massless) : tr = massless tr := by
  have a : tr.m = fun _ _ => 0 := funext fun i => funext fun j => z i j
  cases tr
  dsimp only at a
  cases a
  rfl

theorem Carries.axes (h : Carries tr true) : OnAxes (massless tr) := by
  obtain ⟨p,c,hp,hc,P,X,e,m,_,d⟩ := h
  obtain ⟨s,_,w⟩ := d.stable
  obtain ⟨v,ξ,t,_⟩ := (stable_iff s).mp w
  have eq : P.tr = (massless tr).sub p c hp hc := (same_tr (m rfl)).trans e
  have b : OnAxes P.tr := ⟨s.p,s.c,s.hp,s.hc,P.R.sub s.p s.c s.hp s.hc,v,ξ,t⟩
  rw [eq] at b
  obtain ⟨u,r,k,l,Y,y,z,j⟩ := b
  exact ⟨p ∘ u,c ∘ r,hp.comp k,hc.comp l,Y,y,z,j⟩

theorem Carries.existence (h : Carries tr zero) : LatticeGap.Existence := by
  obtain ⟨_,_,_,_,_,_,_,_,_,f⟩ := h
  obtain ⟨s,_,w⟩ := f.stable
  obtain ⟨v,ξ,a,_⟩ := (stable_iff s).mp w
  exact ⟨_,_,v,a.1,a.2.2.mono fun _ z => ⟨z.1,z.2.1⟩⟩

end SelectedVacua

#print axioms SelectedVacua.same_tr
#print axioms SelectedVacua.Carries.axes
#print axioms SelectedVacua.Carries.existence
