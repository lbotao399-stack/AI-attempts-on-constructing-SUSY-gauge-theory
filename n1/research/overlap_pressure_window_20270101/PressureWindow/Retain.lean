import PressureWindow.Grid

/-! Keep the fixed zero-mass family before making any choice. For a general programme allow an arbitrary residual template with the same geometry and couplings. Only the selected rectangle may have to change. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace PressureWindow

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy SelectedVacua
variable {t v : Trajectory} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}

theorem prescribed (h : OnAxes t) (b : ℕ → ℕ) : Realizes t t b := by
  obtain ⟨u,r,k,l,R,w,ξ,z⟩ := h
  obtain ⟨q,m,e⟩ := farther b k l
  exact ⟨u ∘ q,r ∘ q,k.comp m,l.comp m,e,fun _ _ _ => rfl,
    R.sub q q m m,w,ξ,z.sub m m⟩

theorem complete (b : ℕ → ℕ) (h : OnAxes v)
    (e : massless v = massless (t.sub p c hp hc)) :
    ∃ y, massless y = massless t ∧ Realizes t y b := by
  obtain ⟨u,r,k,l,R,w,ξ,z⟩ := h
  obtain ⟨q,m,x⟩ := farther b (hp.comp k) (hc.comp l)
  have a : massless ((v.sub u r k l).sub q q m m) =
      massless (t.sub ((p ∘ u) ∘ q) ((c ∘ r) ∘ q) ((hp.comp k).comp m) ((hc.comp l).comp m)) :=
    congrArg (fun f : Trajectory => (f.sub u r k l).sub q q m m) e
  obtain ⟨y,s,g,j⟩ := extend_grid a
  refine ⟨y,s,(p ∘ u) ∘ q,(c ∘ r) ∘ q,(hp.comp k).comp m,(hc.comp l).comp m,x,g,?_⟩
  rw [j]
  exact ⟨R.sub q q m m,w,ξ,z.sub m m⟩

theorem on_template (b : ℕ → ℕ) (h : Carries t false) (eq : massless v = massless t) :
    ∃ y, massless y = massless v ∧ Realizes v y b := by
  obtain ⟨p,c,hp,hc,P,X,e,_,_,f⟩ := h
  obtain ⟨s,_,w⟩ := f.stable
  obtain ⟨a,ξ,g,_⟩ := (stable_iff s).mp w
  have j : OnAxes P.tr := ⟨s.p,s.c,s.hp,s.hc,P.R.sub s.p s.c s.hp s.hc,a,ξ,g⟩
  exact complete (t := v) (hp := hp) (hc := hc) b j
    (e.trans (congrArg (fun r : Trajectory => r.sub p c hp hc) eq.symm))

end PressureWindow

#print axioms PressureWindow.prescribed
#print axioms PressureWindow.complete
#print axioms PressureWindow.on_template
