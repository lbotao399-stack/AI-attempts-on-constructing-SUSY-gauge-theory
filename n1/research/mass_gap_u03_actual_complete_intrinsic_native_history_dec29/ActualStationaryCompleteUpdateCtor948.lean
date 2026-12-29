import XuGap.ActualStationaryCompleteRosterHistory948

/-! Actual outgoing rooted roster is the literal disjoint union of
the inherited and newly generated complete-path families; construct
its update witness directly, not by picking independent mass/labels. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteUpdateCtor948
open XuGap.ActualStationaryGeneratedRoster948 XuGap.ActualStationaryGeneratedRosterAdd948
open XuGap.ActualStationaryCompleteFamilyBudget948 XuGap.ActualStationaryCompleteFamilyAdd948
open XuGap.ActualStationaryCompleteRosterHistory948
variable {X M L R:Type} [Fintype X] [Nonempty X] {k:ℕ} {a:ℝ}

def actualOut (G:Family X M L k) (I:Family X M R k)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (hd:∀ x y,0≤d x y) (hρ:∀ x m,0≤ρ x m)
    (C D:ℝ) (hG:budget G d ρ a C) (hI:budget I d ρ a D) :
    RootedRoster k a :=
  ⟨X,M,L⊕R,inferInstance,inferInstance,addFamily G I,d,hd,ρ,hρ,
    (add_budget G I d ρ a C D hG hI).1⟩

def actualUpdate (prev:RootedRoster k a)
    (G:Family X M L k) (I:Family X M R k)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (hd:∀ x y,0≤d x y) (hρ:∀ x m,0≤ρ x m)
    (C q:ℝ) (hG:budget G d ρ a C) (hI:budget I d ρ a (q*prev.mass)):
    RosterUpdate prev (actualOut G I d ρ hd hρ C (q*prev.mass) hG hI) C q :=
  ⟨L,R,G,I,Equiv.refl _,(fun _ _ _=>rfl),hG,hI⟩

theorem actualUpdate_mass (prev:RootedRoster k a)
    (G:Family X M L k) (I:Family X M R k)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (hd:∀ x y,0≤d x y) (hρ:∀ x m,0≤ρ x m)
    (C q:ℝ) (hG:budget G d ρ a C) (hI:budget I d ρ a (q*prev.mass)) (hq:q≤1/2):
    (actualOut G I d ρ hd hρ C (q*prev.mass) hG hI).mass≤C+prev.mass/2 :=
  (actualUpdate prev G I d ρ hd hρ C q hG hI).actual_mass_step hq

end XuGap.ActualStationaryCompleteUpdateCtor948
end

#print axioms XuGap.ActualStationaryCompleteUpdateCtor948.actualUpdate
#print axioms XuGap.ActualStationaryCompleteUpdateCtor948.actualUpdate_mass
