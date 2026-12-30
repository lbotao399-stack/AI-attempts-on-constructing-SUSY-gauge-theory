import StripBound.Room
import StripBound.ChargeShift

/-! A one-mark payment depends on its own support width, even if it is far from the middle. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
variable {n : ℕ} {Y : ℝ}
variable {s κ : ℝ} {G K : ℕ} {p : Mark} {A' : Finset Label}
def oneMark (C s B : ℝ) := Real.exp (C*s*s^3) * (C*B)

theorem centered_mark (p₀ : Rules A h d θ L) (y : Width h d s G)
    (c : 0 < C) (b : 0 < B)
    (charge : Charge A L d 1 r B C (C*B))
    (z : Safe A d 1 w) (band : Band 0 (-(s/2)+1) (s/2-1) w)
    (space : InAxes transverseAxes s 1 w)
    (test : BoundedTests r B w) (len : w.length = 1) : L w ≤ oneMark C s B := by
  refine centered_strip p₀ y zero_lt_one z band (by unfold oneMark; positivity) ?_
  have a := temporal_copies p₀ y y zero_lt_one (mul_pos c b) charge (z.center band)
    (test.slide_by 0 _) (space.earlier _)
  simpa only [slide,List.length_map,len,pow_one,oneMark] using a

theorem one_mark (p₀ : Rules A h d θ L) (y : Width h d s G)
    (hh : 0 < h) (hκ : 0 < κ) (k : κ ≤ 1) (c : 0 < C) (b : 0 < B)
    (charge : Charge A L d 1 r B C (C*B))
    (g : Room A h s κ r B t ℓ w)
    (l : -(d/2) ≤ t) (e : t+ℓ ≤ d/2) (hp : p ∈ w) : L [p] ≤ oneMark C s B := by
  have a := g.subword (List.singleton_sublist.mpr hp)
  have z := (a.slab y k).safe l e
  obtain ⟨q,hq⟩ := bring_back hh (g.short p hp)
  let v := slide 0 (h*q) [p]
  have sp : InAxes transverseAxes s 1 v := a.space.earlier _
  have label : ∀ j ∈ v, j.1 ∈ A := ((a.slab y k).slide_by (h*q)).labels
  have b₀ : Slab A d 1 0 (-(s/2)) (s/2) v :=
    ⟨label,by simp [v,slide],hq,fun j hj =>
      sp.widen (by linarith [y.pos,y.fits] : s ≤ d) le_rfl _ (space_mem.mpr hj)⟩
  have z' := b₀.safe (by linarith [y.pos,y.fits]) (by linarith [y.pos,y.fits])
  rw [p₀.translate hκ q z (z'.margin k)]
  exact centered_mark p₀ y c b charge z' hq sp (a.test.slide_by 0 _) rfl

theorem toll_le (p₀ : Rules A h d θ L) (m : ∀ p ∈ w, L [p] ≤ X) :
    toll L w ≤ (1+X)^w.length := by
  have a := MassLift.weights_mono (fun p => 1 + L [p]) (fun _ => 1+X) w
    (fun p _ => add_nonneg zero_le_one (p₀.pos _)) (fun p h => add_le_add le_rfl (m p h))
  simpa only [toll,List.map_const',List.prod_replicate] using a

#print axioms StripBound.oneMark
#print axioms StripBound.centered_mark
#print axioms StripBound.one_mark
#print axioms StripBound.toll_le

end StripBound
end
