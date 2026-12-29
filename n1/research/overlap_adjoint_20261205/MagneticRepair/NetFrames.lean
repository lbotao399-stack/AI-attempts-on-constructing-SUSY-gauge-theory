import NetDeck
import NetBorel

/-!
# Shared site frames in a nonwinding lift, including all inherited tests
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {V : Type} {O W : V → V → SU2} {z : V → ZMod 2}
open scoped Classical
variable {C : ℕ}
open MeasureTheory

def rectangular (p : V → Shift) (B : Piece V) :=
  ∀ j : Fin 4, ∃ b : ℤ, (∀ x, p (B.embed x) j = b) ∨
    ∃ i : Fin B.d, ∃ a : ℤ, (a=1 ∨ a= -1) ∧
      ∀ x, p (B.embed x) j = b + a * (x i).val

def crossingNumber (p : V → Shift) (n : ℕ) : V → Shift :=
  fun x j => p x j / (n:ℤ)

theorem rectangular.aligned_at {p : V → Shift} {B : Piece V} (a : rectangular p B) (n : ℕ) :
    aligned B (crossingNumber p n) := by
  obtain ⟨b,h|⟨i,u,_,h⟩⟩ := a 1
  · exact Or.inl ⟨b/(n:ℤ),fun x => by rw [crossingNumber,h]⟩
  exact Or.inr ⟨i,fun t => (b+u*t.val)/(n:ℤ),fun x => by rw [crossingNumber,h]⟩

theorem shifted_number (p : V → Shift) {n : ℕ} (a : 0 < n) (l : Shift) :
    crossingNumber (fun x => p x + (n:ℤ) • l) n = translated (crossingNumber p n) l := by
  funext x i
  have b : (n:ℤ) ≠ 0 := by positivity
  simp only [translated,crossingNumber,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Int.add_mul_ediv_left _ _ b]

theorem two_inputs {I J K E : Type} [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace K] [MeasurableSpace E] (F : I → J → E) (x : K → I) (y : K → J)
    (q : Measurable fun p : I × J => F p.1 p.2) (a : Measurable x) (b : Measurable y) :
    Measurable fun p => F (x p) (y p) :=
  q.comp (a.prodMk b)

theorem at_edge {I J : Type} [MeasurableSpace I] {F : I → J → J → SU2}
    (p : Measurable F) (x y : J) : Measurable fun a => F a x y :=
  (measurable_pi_apply y).comp ((measurable_pi_apply x).comp p)

theorem visit_measurable [Fintype V] (B : Piece V) (C : ℕ) :
    Measurable (fun p : (V → V → SU2) × (V → V → SU2) => B.visit C p.1 p.2) := by
  have f : Measurable B.onBox :=
    measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y =>
      (measurable_pi_apply (B.embed y)).comp (measurable_pi_apply (B.embed x))
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y => ?_
  simp only [Piece.visit]
  cases B.place x y with
  | none => exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp measurable_snd)
  | some e =>
    obtain ⟨u,v⟩ := e
    change Measurable (fun p : (V → V → SU2) × (V → V → SU2) =>
      patchLinks (B.onBox p.1) (B.onBox p.2) C B.K u v)
    have g := two_inputs (fun O W : Field B.w => patchLinks O W C B.K)
      (fun p : (V → V → SU2) × (V → V → SU2) => B.onBox p.1)
      (fun p => B.onBox p.2) (repair_borel B.w C B.K)
      (f.comp measurable_fst) (f.comp measurable_snd)
    exact at_edge g u v

theorem run_measurable [Fintype V] (L : List (Piece V)) (C : ℕ) :
    Measurable (fun p : (V → V → SU2) × (V → V → SU2) => perform C p.1 p.2 L) := by
  induction L with
  | nil => exact measurable_snd
  | cons B L ih => exact ih.comp (measurable_fst.prodMk (visit_measurable B C))

theorem gauge_measurable [Fintype V] :
    Measurable (fun p : (V → SU2) × (V → V → SU2) => gauge p.1 p.2) := by
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y => ?_
  exact (((measurable_pi_apply x).comp measurable_fst).mul
    ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp measurable_snd))).mul
    ((measurable_pi_apply y).comp measurable_fst).inv

theorem restored_measurable [Fintype V] (C : ℕ) (L : List (Piece V)) :
    Measurable fun p : (V → SU2) × (V → V → SU2) => restored C L p.1 p.2 := by
  have t := gauge_measurable (V:=V)
  have a := two_inputs (fun O W : V → V → SU2 => perform C O W L)
    (fun p : (V → SU2) × (V → V → SU2) => gauge p.1 p.2)
    (fun p => gauge p.1 p.2) (run_measurable L C) t t
  exact two_inputs gauge (fun p : (V → SU2) × (V → V → SU2) => p.1⁻¹)
    (fun p => perform C (gauge p.1 p.2) (gauge p.1 p.2) L) t measurable_fst.inv a

theorem one_frame (u : SU2) : MeasurePreserving (· * u) gaugeHaar gaugeHaar := by
  have h : Measurable (fun x => x*u) := measurable_id.mul measurable_const
  haveI : IsProbabilityMeasure (Measure.map (· * u) gaugeHaar) := isProbabilityMeasure_map h.aemeasurable
  exact ⟨h,XuGap.ActualSU2HaarU01.haar_unique _⟩

def frames (V : Type) [Fintype V] := Measure.pi (fun _ : V => gaugeHaar)

theorem frame_law [Fintype V] (k : V → Shift) :
    MeasurePreserving (fun g => lifted g k) (frames V) (frames V) :=
  measurePreserving_pi (fun _ => gaugeHaar) (fun _ => gaugeHaar)
    (f:=fun x => (· * (deck (k x))⁻¹)) (fun _ => one_frame _)

def frameMap [Fintype V] (k : V → Shift) : (V → SU2) ≃ᵐ (V → SU2) where
  toFun g := lifted g k
  invFun g x := g x * deck (k x)
  left_inv g := by ext x; simp [lifted]
  right_inv g := by ext x; simp [lifted]
  measurable_toFun := (frame_law k).measurable
  measurable_invFun := measurable_pi_iff.mpr fun x => (measurable_pi_apply x).mul measurable_const

theorem whole_read [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : V → Shift) (C : ℕ) (L : List (Piece V)) (A : V → V → SU2)
    (R : (V → SU2) → (V → V → SU2) → E) :
    (∫ g, R (lifted g k) (restored C L (lifted g k) A) ∂frames V) =
      ∫ g, R g (restored C L g A) ∂frames V := by
  have p : MeasurePreserving (frameMap k) (frames V) (frames V) := frame_law k
  exact p.integral_comp' (fun g => R g (restored C L g A))

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.rectangular.aligned_at
#print axioms XuGap.MagneticGrid.FixedNet.shifted_number
#print axioms XuGap.MagneticGrid.FixedNet.two_inputs
#print axioms XuGap.MagneticGrid.FixedNet.at_edge
#print axioms XuGap.MagneticGrid.FixedNet.visit_measurable
#print axioms XuGap.MagneticGrid.FixedNet.run_measurable
#print axioms XuGap.MagneticGrid.FixedNet.gauge_measurable
#print axioms XuGap.MagneticGrid.FixedNet.restored_measurable
#print axioms XuGap.MagneticGrid.FixedNet.one_frame
#print axioms XuGap.MagneticGrid.FixedNet.frame_law
#print axioms XuGap.MagneticGrid.FixedNet.whole_read
