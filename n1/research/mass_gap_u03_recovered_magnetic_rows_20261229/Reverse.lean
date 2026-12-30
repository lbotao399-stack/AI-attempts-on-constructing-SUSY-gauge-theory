import Recovered.FullCost
import Recovered.Matched

/-! Exchange the two fields and keep every term in an upper estimate, including possible joint contacts. -/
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
theorem reverse_toll (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (Z : Motion d S.n a) (pβ : 0 ≤ β) (u : U ∈ region p S) (v : V ∈ ball S)
    (o : w U ≤ w V + C) :
    logField (S:=S) Z β w U ≤ logField (S:=S) Z β w V + toll p S d β C := by
  have g := (protected_gauge pβ (magnetic_chords s.collar u)).2.2
  have h := (protected_gauge pβ (flat_chords s.collar v)).2.1
  have f := ((moving_columns s Z 0).1 U u).2.2.1
  have e := ((moving_columns s Z 0).2 V v).2.2.1
  have j : -(d.scalar*markPrice p.s^2) ≤ (Z.scalar.action U).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans f)).1
  have k : (Z.scalar.action V).re ≤ d.scalar*4^2 := (Complex.re_le_norm _).trans e
  unfold logField toll
  linarith only [o,j,k,g,h]

def reverseRate (t : Scale p S d a r J D e W) (β C M : ℝ) :=
  (flatVolume S.n/2)/(Real.exp (toll p S d β C)*maximumCost t M)

theorem reverse_pos (t : Scale p S d a r J D e W) (β C : ℝ) (j : 0 ≤ M) :
    0 < reverseRate t β C M :=
  div_pos (half_pos (flat_volume_pos _)) (mul_pos (Real.exp_pos _) (maximum_pos _ j))

def whole (t : Scale p S d a r J D e W) (Z : Motion d S.n a) (k : ℕ) (β C M : ℝ)
    (w : Config S.n → ℝ) (U : Config S.n) (y z : ℝ) : Prop :=
  ∃ q : U ∈ region p S, ∃ P : WordSum S.n, bill t (Z.table U) k q P M ∧
    ∃ E : Plain t (Z.table (flatMove p S U)) k (flat_move q), ∃ j : ℕ,
      w U ≤ w (flatMove p S U) + C ∧
      y = Real.exp (logField (S:=S) Z β w (flatMove p S U)) * E.amount j ∧
      z = Real.exp (logField (S:=S) Z β w U) * charge t (Z.table U) k q P

theorem reverse_price (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (pβ : 0 ≤ β) (m : 0 ≤ M) (U : Config S.n) (y z : ℝ)
    (h : whole s.scale Z k β C M w U y z) : reverseRate s.scale β C M * z ≤ y := by
  obtain ⟨q,P,pb,E,j,o,rfl,rfl⟩ := h
  have g := reverse_toll s Z pβ q (flat_move q) o
  let u := logField (S:=S) Z β w (flatMove p S U)
  have i : Real.exp (logField (S:=S) Z β w U) ≤ Real.exp u * Real.exp (toll p S d β C) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr g
  have a := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (price_marks pb m))
    (Real.exp_pos (logField (S:=S) Z β w U)).le
  have v := a.trans (mul_le_mul_of_nonneg_right i (maximum_pos _ m).le)
  have b : flatVolume S.n/2 ≤ E.amount j :=
    vacuum_part_gap (flat_check _ _ _ _) (flatFrame _ _ _ _).order
      (E.control.trans s.scale.empty.small) _
  refine (mul_le_mul_of_nonneg_left v (reverse_pos _ _ _ m).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left b (Real.exp_pos u).le)
  rw [mul_assoc (Real.exp u),mul_left_comm]
  unfold reverseRate
  rw [div_mul_cancel₀ _ (mul_pos (Real.exp_pos _) (maximum_pos _ m)).ne']

#print axioms XuGap.MagneticGrid.Recovered.reverse_toll
#print axioms XuGap.MagneticGrid.Recovered.reverseRate
#print axioms XuGap.MagneticGrid.Recovered.reverse_pos
#print axioms XuGap.MagneticGrid.Recovered.whole
#print axioms XuGap.MagneticGrid.Recovered.reverse_price

end XuGap.MagneticGrid.Recovered
end
