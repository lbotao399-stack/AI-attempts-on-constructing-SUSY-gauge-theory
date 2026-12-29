import XuGap.Sprint01TripleContact
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Separated Haar insertion and its constant-mass derivative

F,Q,R include the probe. S is the single contact at the distant probe,
D the double contact. q=g²/4, r=1-m. These are undivided coefficients.
-/
noncomputable section
namespace XuGap.Sprint01
open Filter Topology

structure Rows where
  F : ℂ
  Q : ℂ
  R : ℂ
  S : ℂ
  D : ℂ

namespace Rows

def field (x : Rows) (r : ℂ) := -x.F + r^2*x.Q - r*x.R - r*x.S - x.D
def raw (x : Rows) (r : ℂ) := x.F - r^2*x.Q + r*x.R + r*x.S + x.D
def active (x : Rows) := x.F - x.Q + x.R
def opposite (x : Rows) := -2*x.Q + x.R
def farPrime (x dx : Rows) := x.S - dx.S - dx.D

theorem orientation (x : Rows) (r : ℂ) : x.field r = -x.raw r := by
  unfold field raw
  ring

end Rows

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
variable (d : Readout I V) {A B : I → I → ℂ}

def pack (v : V) (A B : I → I → ℂ) (w i : I) (E q : ℂ) : Rows where
  F := E * d.pair v w i
  Q := q * contract A (d.four v w i)
  R := q * singleRow B (d.pair v) w i
  S := 2*q * dotRow B w (d.pair v i)
  D := 2*q * dotRow B w (d.N i) * d.L v

/-- The precise comparison performed in check_ket: only j,k are fields,
and the remote rows of the test matrix are zero. -/
theorem checker (h : Kernel d.N A B) (w i : I) (hw : d.N w i = 0)
    (zeroRow : ∀ k, B w k = 0) (v : V) :
    contract A (fun j k => d.L (d.X w (d.X i (d.col j (d.col k v))))) / 2 =
    contract A (d.four v w i) / 2 -
      (tr B / 2 * d.pair v w i - dotRow B i (d.pair v w)) := by
  have h₁ (j k : I) : d.L (d.X w (d.X i (d.col j (d.col k v)))) =
      d.four v w i j k + Readout.singles d.N (d.pair v) w i j k +
      Readout.pf4 d.N w i j k * d.L v := by
    rw [← d.orderedFour, d.front, d.afterOne, hw, zero_mul, add_zero]
  have red := h.reduceFour (d.pair v) (d.four v w i) (d.L v) 1 w i hw
  simp only [one_pow, one_mul, mul_one] at red
  have hz (u : I → ℂ) : dotRow B w u = 0 := by simp [dotRow, zeroRow]
  simp_rw [h₁]
  rw [red, hz, hz, singleRow]
  ring

/-- Positive physical exponent, W first. The r on the cubic term
is from the differentiated D_m itself. No Haar identity is assumed. -/
def physical (t : ℂ) (ht : t ≠ 0) (v : V) (A : I → I → ℂ) (w i : I) (E q : ℂ) : ℂ :=
  let Y := (d.scale t ht).col
  E * (Complex.I^2 * d.L (Y w (Y i v))) +
    q*t^2 * contract A (fun j k => Complex.I^4 * d.L (Y w (Y i (Y j (Y k v)))))

theorem factor (h : Kernel d.N A B) (t : ℂ) (ht : t ≠ 0) (v : V)
    (w i : I) (hw : d.N w i = 0) (E q : ℂ) :
    physical d t ht v A w i E q =
      t^2 * (pack d v A B w i E q).field (t^2) := by
  unfold physical
  dsimp only
  rw [d.rootsTwo, hw, zero_mul, add_zero]
  simp_rw [d.rootsFour t ht]
  rw [h.reduceFour _ _ _ _ w i hw]
  unfold Rows.field pack
  dsimp only
  ring

namespace Rows

/-- Apply after the common fixed-weight linear read. The marked row is
the derivative of the stripped ket coefficients, without the leg factors. -/
structure Tangent (p : ℂ → Rows) (dx : Rows) : Prop where
  f : HasDerivAt (fun m => (p m).F) dx.F 0
  q : HasDerivAt (fun m => (p m).Q) dx.Q 0
  r : HasDerivAt (fun m => (p m).R) dx.R 0
  s : HasDerivAt (fun m => (p m).S) dx.S 0
  d : HasDerivAt (fun m => (p m).D) dx.D 0

theorem rawDerivative {p : ℂ → Rows} {dx : Rows} (hp : Tangent p dx) :
    HasDerivAt (fun m => (p m).raw (1-m))
      (dx.active - (p 0).opposite - (p 0).farPrime dx) 0 := by
  have hr : HasDerivAt (fun m : ℂ => 1 - m) (-1) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_sub 1
  have h := (((hp.f.sub ((hr.mul hr).mul hp.q)).add (hr.mul hp.r)).add
    (hr.mul hp.s)).add hp.d
  unfold active opposite farPrime raw
  simp only [pow_two]
  convert h using 1
  ring

/-- The only Ward input is the original undivided Haar balance near zero.
A zero at one value of the mass would not suffice. -/
theorem markedBalance {p : ℂ → Rows} {dx : Rows} (hp : Tangent p dx)
    (haar : ∀ᶠ m : ℂ in 𝓝 0, (1-m) * (p m).field (1-m) = 0) :
    dx.active = (p 0).opposite + (p 0).farPrime dx ∧
    -dx.active = 2*(p 0).Q + (-(p 0).R) - (p 0).farPrime dx := by
  have hn : ∀ᶠ m : ℂ in 𝓝 0, 1-m ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (by norm_num)
  have h0 : (fun m : ℂ => (p m).raw (1-m)) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hn, haar] with m hm he
    rw [orientation] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)
  have hz := (rawDerivative hp).unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq h0)
  have eq := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hz)
  constructor
  · rw [eq, add_comm]
  · rw [eq, opposite]
    ring

/-- The false transcription uses the same numerical RAW Q. -/
theorem phaseErrors (x : Rows) :
    x.active - (x.F + x.Q + x.R) = -2*x.Q ∧
    x.opposite - (2*x.Q + x.R) = -4*x.Q ∧
    (x.opposite = 2*x.Q + x.R ↔ x.Q = 0) := by
  unfold active opposite
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · intro he
    linear_combination -1/4 * he
  · intro he
    rw [he]
    ring

end Rows
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Rows
#print axioms XuGap.Sprint01.Rows.field
#print axioms XuGap.Sprint01.Rows.raw
#print axioms XuGap.Sprint01.Rows.active
#print axioms XuGap.Sprint01.Rows.opposite
#print axioms XuGap.Sprint01.Rows.farPrime
#print axioms XuGap.Sprint01.Rows.orientation
#print axioms XuGap.Sprint01.pack
#print axioms XuGap.Sprint01.checker
#print axioms XuGap.Sprint01.physical
#print axioms XuGap.Sprint01.factor
#print axioms XuGap.Sprint01.Rows.Tangent
#print axioms XuGap.Sprint01.Rows.rawDerivative
#print axioms XuGap.Sprint01.Rows.markedBalance
#print axioms XuGap.Sprint01.Rows.phaseErrors
