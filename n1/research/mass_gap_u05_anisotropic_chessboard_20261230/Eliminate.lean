import StripBound.Spatial

/-! A full-length column has a cost proportional to the length of the period. -/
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
theorem eliminate (p : Rules A h d θ L) (q : Width h d ℓ H) (hd : 0 < δ)
    (hx : 0 < X) (g : Charge A L d δ r B C X)
    (s : Safe A d δ w) (b : BoundedTests r B w) (hs : S.Nodup) (e : InAxes S ℓ δ w) :
    L w ≤ perAxis C d H S.length * X ^ w.length := by
  induction S generalizing w with
  | nil =>
    simpa only [perAxis,List.length_nil,pow_zero,div_one] using g w s b
  | cons μ S ih =>
    obtain ⟨hm,hs⟩ := List.nodup_cons.mp hs
    have own := e μ List.mem_cons_self
    have e' : InAxes S ℓ δ w := fun ν hn => e ν (List.mem_cons_of_mem _ hn)
    apply centered_strip p q hd s own (by unfold perAxis; positivity)
    intro z hz
    let f := orient θ μ ℓ (slide μ (ℓ/2) w)
    have su := stack_safe q hd.le (f := f) (fun j => (s.center own).orient p j) hz
    have bu : BoundedTests r B (stack μ ℓ d f z) :=
      BoundedTests.place (fun j _ => (b.slide_by μ (ℓ/2)).orient θ μ ℓ j) μ ℓ _
    have len : (stack μ ℓ d f z).length = w.length * (2*H) := by
      rw [stack,placed_length (k := w.length) (by
        intro j _
        rw [show f j = _ from rfl,orient_length,slide,List.length_map]),hz]
    have he := ih su bu hs (spread_remaining e' hm θ z d)
    rw [len] at he
    rw [List.length_cons,mul_pow,perAxis_pow C d q.steps,← pow_mul]
    exact he

def transverseAxes : List (Fin 4) := [1,2,3]

theorem column (p : Rules A h d θ L) (q : Width h d ℓ H) (hd : 0 < δ)
    (hx : 0 < X) (g : Charge A L d δ r B C X) (s : Safe A d δ w)
    (b : BoundedTests r B w) (e : InAxes transverseAxes ℓ δ w) :
    L w ≤ Real.exp (C*d*ℓ^3) * X ^ w.length := by
  have nd : transverseAxes.Nodup := by decide
  have bound := eliminate p q hd hx g s b nd e
  have re : C*d^4 / (2*(H:ℝ))^3 = C*d*ℓ^3 := by
    have hp : 0 < (H:ℝ) := by exact_mod_cast q.steps
    rw [div_eq_iff (by positivity),q.side]
    ring
  rwa [perAxis,show transverseAxes.length = 3 by rfl,re] at bound

#print axioms StripBound.eliminate
#print axioms StripBound.transverseAxes
#print axioms StripBound.column

end StripBound
end
