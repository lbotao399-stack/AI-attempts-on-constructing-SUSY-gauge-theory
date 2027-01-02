import Su2Network.Physical

/-! The rooted local norm of every derivative of the original log Pfaffian, and evaluation on the full real SU(2) chart. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01

structure RealChartLaw : Prop where
  skew (i : Fin 3) : (generator i)ᵀ = -generator i
  span (A : ColorM) (h : Aᵀ = -A) :
    ∑ i : Fin 3, A (i+1) (i+2) • generator i = A
  bound (i : Fin 3) : ‖generator i‖ ≤ 1
  reverse {n : ℕ} (U : Config n) (u : Chart n) (e : Link n) :
    (move U u e)ᵀ * move U u e = 1
  determinant (A : Mat2) (ha : A.trace = 0) : (NormedSpace.exp ℂ A).det = 1
  commutator (i j : Fin 3) :
    column j (generator i) =
      ((1/2:ℂ) • colorBasis i) * colorBasis j - colorBasis j * ((1/2:ℂ) • colorBasis i)
  conjugate (z : Fin 3 → ℂ) (j : Fin 3) :
    column j (NormedSpace.exp ℂ (adjointAxis z)) =
      NormedSpace.exp ℂ (fundamentalAxis z) * colorBasis j * NormedSpace.exp ℂ (-fundamentalAxis z)
  adjoint (t : Fin 3 → ℝ) :
    adMatrix (chartSU2 t) = NormedSpace.exp ℂ (adjointAxis (fun i => t i))
  physical {n : ℕ} (U : Config n) (t : Label n → ℝ) :
    move U (fun a => t a) = actual (moveSU2 U t)
  center {n : ℕ} (U : Config n) : moveSU2 U 0 = U

structure SeriesLaw : Prop where
  minimum {n : ℕ} [NeZero n] (L : List (Label n)) :
    ∃ (x : Site n) (w : List (Label n)), (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w x = extent L
  radius (M : ℝ) (hm : 0 ≤ M) : Room (window M hm) M
  operator {n : ℕ} [NeZero n] {d : Window} {β m M : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) :
    FineRows d (fun u => Scalar.relative U m (move U u)) (relativeCost d.rate M * d.radius)
  trace {n : ℕ} [NeZero n] {d : Window} {β m M : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) :
    Nonempty (Expansion d (logarithm U m)
      (Fintype.card (Slot (n*3)) * budget d M) (slotCost (d.rate/2) * budget d M))
  analytic {n : ℕ} {d : Window} {F : Chart n → ℂ} {b c : ℝ} (E : Expansion d F b c) :
    HasFPowerSeriesOnBall F (power E) 0 (ENNReal.ofReal d.radius)
  orders {n : ℕ} {d : Window} {F : Chart n → ℂ} {b c : ℝ} {k : ℕ} (E : Expansion d F b c) (v : Fin k → Label n) :
    vertex F v = ∑ σ : Equiv.Perm (Fin k), coefficient E ⟨k,v ∘ σ⟩
  series {n : ℕ}
      {d : Window}
      {F : Chart n → ℂ}
      {b c : ℝ}
      (E : Expansion d F b c)
      {u : Chart n}
      (hu : Inside d.radius u) :
    HasSum (fun k => homogeneous F k u) (F u)

structure RootedLaw : Prop where
  constant {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) : logarithm U m 0 = 0
  tail {n : ℕ} {d : Window} {F : Chart n → ℂ} {b c : ℝ} (E : Expansion d F b c) (a : Label n)
    {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ d.radius) (k : ℕ) :
    Summable (fun j => rootedDegree F (d.rate/2) a (j+k) * t^(j+k)) ∧
    (∑' j, rootedDegree F (d.rate/2) a (j+k) * t^(j+k)) ≤ c * (t/d.radius)^k
  first {n : ℕ} {d : Window} {F : Chart n → ℂ} {b c : ℝ} (E : Expansion d F b c) (a : Label n) {t : ℝ}
    (ht : 0 ≤ t) (hs : t ≤ d.radius) :
    (∀ k ∈ Finset.Icc 1 4, rootedDegree F (d.rate/2) a k ≤ c / d.radius^k) ∧
    (∑' j, rootedDegree F (d.rate/2) a (j+5) * t^(j+5)) ≤ c * (t/d.radius)^5
  norm {n : ℕ} [NeZero n] {d : Window} {β m M : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (a : Label (n*3)) :
    AnalyticAt ℂ (logarithm U m) 0 ∧
    (∀ k : ℕ, (∑ v : Fin k → Label (n*3), ‖vertex (logarithm U m) v‖ *
       (if a ∈ List.ofFn v then Real.exp (d.rate/2 * extent (List.ofFn v)) else 0)) ≤
       k.factorial * (slotCost (d.rate/2) * budget d M) / d.radius^k) ∧
    Summable (fun k => rootedDegree (logarithm U m) (d.rate/2) a k * d.radius^k) ∧
    (∑' k, rootedDegree (logarithm U m) (d.rate/2) a k * d.radius^k) ≤
      slotCost (d.rate/2) * budget d M ∧
    ∀ r, 0 ≤ r → r ≤ d.radius →
      (∑' j, rootedDegree (logarithm U m) (d.rate/2) a (j+5) * r^(j+5)) ≤
        slotCost (d.rate/2) * budget d M * (r/d.radius)^5
  value {n : ℕ} [NeZero n]
      {d : Window} {β m M : ℝ}
      {U : Config (n*3)}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (t : Label (n*3) → ℝ) (ha : moveSU2 U t ∈ closure {V | gaugeDensity β V ≠ 0})
    {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ d.radius) (ht : ∀ a, |t a| ≤ r) :
    HasSum (fun k => homogeneous (logarithm U m) k (fun a => t a))
      ((vacuumLog (moveSU2 U t) m - vacuumLog U m : ℝ) : ℂ) ∧
    ‖((vacuumLog (moveSU2 U t) m - vacuumLog U m : ℝ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 4, homogeneous (logarithm U m) k (fun a => t a)‖ ≤
      Fintype.card (Slot (n*3)) * budget d M * (r/d.radius)^5

end XuGap.Su2Construction.Network
end
