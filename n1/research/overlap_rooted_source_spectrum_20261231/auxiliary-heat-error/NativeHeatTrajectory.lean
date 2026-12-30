import NativePairIsometry
import ActualPairScalar
import ActualHeatScheduleObstruction

/-! Actual regular gauge fibers at one fixed physical period and the
original Heat §3 comparison clock. The scalar extraction is exactly
Tr(H Pi), and the literal native Fock norm demonstrably does NOT converge
to the occupied unit ket. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.Heat
open TwistedVacuum NormedSpace Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
open Step17Source.Occupied.Native
variable {N:ℕ+} {U:Paper.GaugeField (N*2)}

theorem actual_native_trace_extraction (h:Paper.Regular (Paper.fermionLinks U)) (u:ℝ) :
    (WithLp.equiv 2 (PairState (ActualPair h)→ℂ)).symm
      (exp ((u:ℂ)•many (diagonal (fun i:PairBit (ActualPair h)=>(actualLam h i.1:ℂ)))) *ᵥ nativeInitialPairKet)
        =
      Complex.exp ((u:ℂ)*trace (Hlinked N U*occupiedLinked N U))•
        nativeExtracted (actualLam h) u := by
  rw [native_heat_image,actual_trace_occupied,←Complex.ofReal_mul,←Complex.ofReal_exp]

/-- The typed actual regular fibers and exact source relations imply
divergence of the squared raw scalar-extracted Hilbert ket norm.
These are the whole ket states in an actual orthonormal paired frame,
not ratios of marked local observables. -/
theorem actual_native_trajectory_diverges {ι:Type} {l:Filter ι}
    (x k d a0:ℝ) (hk:0<k) (hd:0<d) (ha0:0<a0)
    (a y:ι→ℝ) (ha:∀ i,0<a i) (hy:∀ i,y i=x+k*Real.log (a0/a i))
    (hyinf:Tendsto y l atTop)
    (n:ι→ℕ+) (hn:∀ i,(n i).val=d/a i)
    (G:∀ i,Paper.GaugeField ((n i)*2))
    (reg:∀ i,Paper.Regular (Paper.fermionLinks (G i))) :
    Tendsto (fun i=>‖nativeExtracted (actualLam (reg i)) (heatClock (y i))-
      nativeOccupied (actualLam (reg i))‖^2) l atTop := by
  refine tendsto_atTop_mono' l ?_
    (actual_schedule_norm_lower_diverges x k d a0 hk hd ha0 a y ha hy hyinf)
  filter_upwards with i
  rw [←hn i]
  exact actual_native_whole_ket_lower (reg i) (heatClock_nonneg (y i))

#print axioms actual_native_trace_extraction
#print axioms actual_native_trajectory_diverges
end Step18Aux.Heat
