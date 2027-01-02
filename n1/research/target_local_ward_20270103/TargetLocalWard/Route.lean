import TargetLocalWard.Smooth

/-! Finite words of physical links with specified endpoints. Reversal is inversion of the entire word. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
variable {P : Set (Edge N)} {v w z : Lattice N}
inductive Route (P : Set (Edge N)) : Lattice N → Lattice N → Type
  | stay (v : Lattice N) : Route P v v
  | link (e : Edge N) (he : e ∈ P) : Route P e.1 (e.1 + unitStep e.2)
  | back {v w : Lattice N} : Route P v w → Route P w v
  | join {v w z : Lattice N} : Route P v w → Route P w z → Route P v z

def Route.hol : {v w : Lattice N} → Route P v w → GaugeField N → SU2
  | _,_,.stay _,_ => 1
  | _,_,.link e _,U => U e
  | _,_,.back p,U => (p.hol U)⁻¹
  | _,_,.join p q,U => p.hol U * q.hol U

def Route.period : {v w : Lattice N} → Route P v w → (Line N →L[ℝ] ℝ)
  | _,_,.stay _ => 0
  | _,_,.link e _ => ContinuousLinearMap.proj e
  | _,_,.back p => -p.period
  | _,_,.join p q => p.period + q.period

theorem Route.gauge (p : Route P v w) (g : Lattice N → SU2) (U : GaugeField N) :
    p.hol (gaugeTransform g U) = g v * p.hol U * (g w)⁻¹ := by
  induction p with
  | stay => simp [Route.hol]
  | link => simp only [Route.hol,gaugeTransform]
  | back p hp => simp only [Route.hol,hp]; group
  | join p q hp hq => simp only [Route.hol,hp,hq]; group

theorem Route.localizes (p : Route P v w) (U V : GaugeField N) (h : ∀ e ∈ P, U e = V e) :
    p.hol U = p.hol V := by
  induction p with
  | stay => simp only [Route.hol]
  | link e he => simpa only [Route.hol] using h e he
  | back p hp => simp only [Route.hol,hp]
  | join p q hp hq => simp only [Route.hol,hp,hq]

theorem Route.smooth (p : Route P v w) : Smooth (fun x => p.hol (links x)) := by
  induction p with
  | stay => simp only [Route.hol]; exact fun _ _ => contDiff_const
  | link e _ => simpa only [Route.hol] using smooth_link e
  | back p hp => simp only [Route.hol]; exact hp.inv
  | join p q hp hq => simp only [Route.hol]; exact hp.mul hq

end
end TargetLocalWard

#print axioms TargetLocalWard.Route
#print axioms TargetLocalWard.Route.hol
#print axioms TargetLocalWard.Route.period
#print axioms TargetLocalWard.Route.gauge
#print axioms TargetLocalWard.Route.localizes
#print axioms TargetLocalWard.Route.smooth
