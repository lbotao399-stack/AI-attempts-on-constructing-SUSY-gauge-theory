import StripBound.Units

/-! Eliminate one centered transverse direction at a time. -/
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
def InAxes (S : List (Fin 4)) (ℓ δ : ℝ) (w : Word) :=
  ∀ ν ∈ S, Band ν (-(ℓ/2)+δ) (ℓ/2-δ) w

theorem Safe.center (g : Safe A d δ w) (e : Band μ (-(ℓ/2)+δ) (ℓ/2-δ) w) :
    Slab A d δ μ 0 ℓ (slide μ (ℓ/2) w) := by
  have s : Slab A d δ μ (-(ℓ/2)) (ℓ/2) w :=
    ⟨g.labels,g.sep,e,fun ν _ => g.inside ν⟩
  have h := s.slide_by (ℓ/2)
  rwa [neg_add_cancel,add_halves] at h

theorem centered_strip (p : Rules A h d θ L) (q : Width h d ℓ H) (hd : 0 < δ)
    (s : Safe A d δ w) (e : Band μ (-(ℓ/2)+δ) (ℓ/2-δ) w) (c : 0 < C)
    (b : Copies θ μ ℓ d H L (slide μ (ℓ/2) w) C) : L w ≤ C := by
  have a := s.center e
  have a' := a.safe (by linarith [q.fits,q.pos]) q.fits
  have eq : L w = L (slide μ (ℓ/2) w) := by
    obtain ⟨k,hk⟩ := q.step
    rw [hk] at a' ⊢
    exact p.translate hd k s a'
  rw [eq]
  exact single_strip p q hd a c b

theorem spread_remaining (g : InAxes S ℓ δ w) (dis : μ ∉ S)
    (θ : Fin 4 → Label → Label) (x : List Bool) (d : ℝ) :
    InAxes S ℓ δ (stack μ ℓ d (orient θ μ ℓ (slide μ (ℓ/2) w)) x) := by
  intro ν hn
  have ne : ν ≠ μ := fun h => dis (h ▸ hn)
  exact place_other (fun j _ => ((g ν hn).slide_other ne (ℓ/2)).orient ne θ ℓ j) ne ℓ _

def Charge (A : Finset Label) (L : Word → ℝ) (d δ : ℝ) (r : ℕ) (B C X : ℝ) : Prop :=
  ∀ w, Safe A d δ w → BoundedTests r B w →
    L w ≤ Real.exp (C*d^4) * X ^ w.length

def perAxis (C d : ℝ) (H k : ℕ) : ℝ := Real.exp (C*d^4 / (2*(H:ℝ))^k)

theorem perAxis_pow (C d : ℝ) (hH : 1 ≤ H) (k : ℕ) :
    perAxis C d H (k+1) ^ (2*H) = perAxis C d H k := by
  have h : 0 < (H:ℝ) := by exact_mod_cast hH
  unfold perAxis
  rw [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,pow_succ (2*(H:ℝ)) k,← div_div,
    mul_div_cancel₀ _ (by positivity)]

#print axioms StripBound.InAxes
#print axioms StripBound.Safe.center
#print axioms StripBound.centered_strip
#print axioms StripBound.spread_remaining
#print axioms StripBound.Charge
#print axioms StripBound.perAxis
#print axioms StripBound.perAxis_pow

end StripBound
end
