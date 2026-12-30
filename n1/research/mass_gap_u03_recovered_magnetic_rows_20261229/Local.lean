import Recovered.Control
import Recovered.Smoothing

/-! A single local test on both sides and the original joint contact column. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
variable {Z : Motion d S.n a} {w : Config S.n → ℝ} {C : ℝ}
variable {l : ℝ} {m : ℕ}
variable {M : ℝ}
structure Terms (t : Scale p S d a r J D e W) where
  β : ℝ
  C : ℝ
  M : ℝ
  ρ : ℝ
  σ : ℝ
  θ : ℝ
  η : ℝ
  lower : ℝ
  gauge : 0 ≤ β
  size : 0 ≤ M
  enough : 0 < ρ
  enough' : 0 < σ
  first : θ < crossRate p S d β C
  last : η < reverseRate t β C M
  pos : 0 < lower

variable (v : Terms t)

def Terms.price := share p S d v.β v.C v.ρ v.θ v.lower
def Terms.cap := 1/reverseShare t v.β v.C v.M v.σ v.η v.lower

theorem Terms.price_pos : 0 < v.price := share_pos v.first v.enough v.pos
theorem Terms.cap_pos : 0 < v.cap :=
  div_pos zero_lt_one (reverse_share_pos v.last v.enough' v.pos)

structure TestAt (v : Terms t) (L : Micro S) where
  motion : Motion d S.n a
  width : ℕ
  rest : Config S.n → ℝ
  side : ℕ
  route : Chain L.side side
  final : Bond side S.n
  access : lowerOn final (region p S ∪ ball S) v.lower
  pair : consistent t motion width v.β v.C rest L (route.step final) v.ρ v.θ
  all : inspected t motion width v.β v.C v.M rest L (route.step final) (total L) v.σ v.η

variable {s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W} {v₀ : Terms s.scale}

theorem relative_columns (c : TestAt v₀ L) (p₀ : 0 < L.vac.integral) :
    v₀.price ≤ L.quotient (3^p.j) ∧ (total L).integral/L.vac.integral ≤ v₀.cap := by
  have i : lowerOn c.final (ball S) v₀.lower :=
    fun U V h => c.access U V (Or.inr h)
  have j : lowerOn c.final (region p S) v₀.lower :=
    fun U V h => c.access U V (Or.inl h)
  exact ⟨(relative s v₀.gauge p₀ (last_visit p L c.route i)
      v₀.enough v₀.pos v₀.first c.pair).2,
    reverse_relative s v₀.gauge v₀.size p₀ (last_floor c.route j (total L))
      v₀.enough' v₀.pos v₀.last c.all⟩

#print axioms XuGap.MagneticGrid.Recovered.Terms
#print axioms XuGap.MagneticGrid.Recovered.Terms.price
#print axioms XuGap.MagneticGrid.Recovered.Terms.cap
#print axioms XuGap.MagneticGrid.Recovered.Terms.price_pos
#print axioms XuGap.MagneticGrid.Recovered.Terms.cap_pos
#print axioms XuGap.MagneticGrid.Recovered.TestAt
#print axioms XuGap.MagneticGrid.Recovered.relative_columns

end XuGap.MagneticGrid.Recovered
end
