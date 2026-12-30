import StripBound.Outer
import StripBound.Packing

/-! The two arbitrary endpoint prices are paid once, outside the power of the insertion rate. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
theorem combine_pattern {m : ℕ → Word} (k : ℕ)
    (a : Pattern D ℓ (-ℓ + -(k*ℓ)) 1 (slide 0 (-(k*ℓ)) u) X)
    (b : Pattern D ℓ (0+k*ℓ) 1 (slide 0 (k*ℓ) v) B)
    (c : Pattern D ℓ (-(k*ℓ)) (2*k) (m k) h) :
    Pattern D ℓ (-(((k+1:ℕ):ℝ)*ℓ)) (2*(k+1)) (sweep ℓ u m v k) (X*h*B) := by
  rw [show -(((k+1:ℕ):ℝ)*ℓ) = -ℓ + -(k*ℓ) by push_cast;ring,
    show 2*(k+1)=1+2*k+1 by omega]
  apply Pattern.join
  · apply a.join
    rw [show -ℓ + -(k*ℓ) + ((1:ℕ):ℝ)*ℓ = -(k*ℓ) by push_cast;ring]
    exact c
  rw [show -ℓ + -(k*ℓ) + ((1+2*k:ℕ):ℝ)*ℓ = 0+k*ℓ by push_cast;ring]
  exact b

theorem sweep_bound (e : Inputs χ z₀ D) (σ : Selection χ) (q : PointClauses σ.S G o)
    (a : Admissible D ℓ) (H : ℕ → Word) (Y : ℕ → ℝ)
    (p : ∀ k : ℕ, Pattern D ℓ (-(k*ℓ)) (2*k) (H k) (Y k))
    (hu : EndAt (-ℓ) ℓ u) (hv : EndAt 0 ℓ v) (o' : ∀ k, Ordered (sweep ℓ u H v k)) :
    Dominated Y (fun k => val σ.S (sweep ℓ u H v k)) := by
  refine two_ends q e.conventions H Y ℓ ?_ u v hu hv o'
  intro w v hw hz h' h'' ord
  obtain ⟨C,c,f⟩ := outer_pattern e h' hw
  obtain ⟨B,b,g⟩ := outer_pattern e h'' hz
  refine ⟨C*B,mul_nonneg c b,fun k => ?_⟩
  have r := combine_pattern (m := H) k (f _) (g _) (p k)
  exact (r.estimate e a σ (ord k)).trans_eq (by ring)

def centerWord (θ : Fin 4 → Label → Label) (p : Mark) (M : ℕ) (s ℓ : ℝ) (k : ℕ) :=
  train s (-(k*ℓ)) (mirror (reflM θ 0) (switches θ p (k*M))) ++
    train s 0 (switches θ p (k*M))

theorem Scheme.block (c : Scheme P R ε ℓ s M) (a : Small A R P.r ε p) (k : ℕ) :
    Pattern D ℓ (-(k*ℓ)) (2*k) (centerWord D.θ p M s ℓ k) ((rate P R ε ^ 2)^(k*M)) := by
  have l := a.switches P.family (k*M)
  have x := c.pack (mirror_profiles l P.family)
    ((mirror_size _ _).trans (switches_length _ _ _)) (-(k*ℓ))
  have y := c.pack l (switches_length _ _ _) 0
  rw [two_mul,← pow_mul, two_mul,pow_add]
  exact x.join (by rwa [neg_add_cancel])

#print axioms StripBound.combine_pattern
#print axioms StripBound.sweep_bound
#print axioms StripBound.centerWord
#print axioms StripBound.Scheme.block

end StripBound
end
