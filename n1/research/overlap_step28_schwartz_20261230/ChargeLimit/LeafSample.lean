import ChargeLimit.LeafLoop
import ChargeLimit.AdapterSpin

/-! The first derivative of the measured clover on a general differentiable path in all colors. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {s r : Bool}

def sample (F : Faces (N*2)) (i j : Fin 4) (x : Sites N) :=
  (1/4:ℝ) * ∑ s, ∑ r, F i j (start (fineSite x) i j s r)

theorem Tangent.oriented (h : Tangent U A) (x : Sites N) (i j : Fin 4)
    (s r : Bool) (a : Fin 3) :
    HasDerivAt (fun t => Clover.ori s * Clover.ori r *
      Clover.color (Clover.loop (U t) x i j s r) a)
      ((-1/2:ℂ) * (curl (A a) i j (start x i j s r) : ℂ)) 0 := by
  apply ((color (h.around x i j s r) a).const_mul (Clover.ori s * Clover.ori r)).congr_deriv
  rw [corners]
  cases s <;> cases r <;> simp [direction,Clover.ori]

theorem Tangent.clover (h : Tangent u D) (x : Sites N) (i j : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => Clover.strength (u t) x i j a)
      ((-1/2:ℂ) * (sample (curl (D a)) i j x : ℂ)) 0 := by
  have he := (HasDerivAt.fun_sum (u:=Finset.univ) fun s _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun r _ =>
      h.oriented (fineSite x) i j s r a).const_mul (1/4:ℂ)
  apply he.congr_deriv
  simp only [sample,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.ofReal_sum,← Finset.mul_sum]
  ring

theorem Tangent.physical (h : Tangent u D) (x : Sites N) (i j : Fin 4) (a : Fin 3) :
    HasDerivAt (fun t => Adapter.physical (u t) x i j a)
      (sample (curl (D a)) i j x : ℂ) 0 := by
  apply ((h.clover x i j a).const_mul (-2:ℂ)).congr_deriv
  ring

end ChargeLimit.Tree
