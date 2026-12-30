import Recovered.ProductLaw

/-! The reverse price may be paid for the same original pair. No other source needs a reverse estimate. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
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
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W} {b₀ : Terms s.scale}
variable {F : Boxes S} {I : ℕ → ℕ} {z₀ : SectorLimits F I}
variable {R : ℕ → ℝ} {P : ∀ k, 0 < R k} {Z : ShellSelection P z₀}
variable {h₀ : C(PairBox,ℝ)} {v : Terms s.scale}


structure Return (v : Terms t) (L : Micro S) where
  motion : Motion d S.n a
  width : ℕ
  rest : Config S.n → ℝ
  side : ℕ
  route : Chain L.side side
  final : Bond side S.n
  access : lowerOn final (region p S) v.lower
  check : inspected t motion width v.β v.C v.M rest L (route.step final)
    (L.pair (3^p.j)) v.σ v.η

def revisited (v : Terms t) (z₀ : SectorLimits F I) :=
  ∃ᶠ t in inOrder, Nonempty (Return v (z₀.stage t))

def onReturn (v : Terms t) (z₀ : SectorLimits F I) :=
  inOrder ⊓ Filter.principal {u | Nonempty (Return v (z₀.stage u))}

theorem revisit_cap (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W) (v : Terms s.scale) :
    ∀ᶠ t in onReturn v z₀, (wind p).read (z₀.stage t) ≤ v.cap := by
  have h : ∀ᶠ t in onReturn v z₀, Nonempty (Return v (z₀.stage t)) := by
    exact mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [h,(sector_admitted z₀).filter_mono
    (show onReturn v z₀ ≤ inOrder from inf_le_left)] with u c g
  obtain ⟨c⟩ := c
  change testPair (z₀.stage u) (unitProbe (3^p.j) 0) (unitProbe (3^p.j) Real.pi) ≤ _
  rw [actual_test]
  exact reverse_relative s v.gauge v.size g.1 (last_floor c.route c.access _)
    v.enough' v.pos v.last c.check

def hold (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W) {v : Terms s.scale}
    (b : revisited v z₀) (c : translations z₀ (onReturn v z₀)) : Holding z₀ where
  along := onReturn v z₀
  live := frequently_iff_neBot.mp b
  fine := inf_le_left
  motion := c
  one := wind p
  useful := by
    change 0 < profileMass S (unitProbe (3^p.j) 0)*profileMass S (unitProbe (3^p.j) Real.pi)
    rw [winding_mass]
    exact profiles_positive _ (by positivity)
  roof := v.cap
  bound := revisit_cap s v

theorem translations.mono {E L : Filter (ℕ × ℕ)} (c : translations z₀ L) (e : E ≤ L) :
    translations z₀ E := by
  intro x i
  obtain ⟨U,u,h⟩ := c x i
  exact ⟨U,u,h.mono fun _ v y hy => (v y hy).mono_left e⟩

#print axioms XuGap.MagneticGrid.Recovered.Return
#print axioms XuGap.MagneticGrid.Recovered.revisited
#print axioms XuGap.MagneticGrid.Recovered.onReturn
#print axioms XuGap.MagneticGrid.Recovered.revisit_cap
#print axioms XuGap.MagneticGrid.Recovered.hold
#print axioms XuGap.MagneticGrid.Recovered.translations.mono

end XuGap.MagneticGrid.Recovered
end
