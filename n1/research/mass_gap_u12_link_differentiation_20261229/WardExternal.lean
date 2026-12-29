import XuGap.WardCarried

/-!
# The full ordered external word on a moving gauge history

The first row is the equation covector before D. The second row
is the ordinary shift. One birth kernel serves the whole list.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

structure External (n : ℕ) (I : Type) where
  f : Config n → I → Test (Slot n)
  v : Config n → I → Test (Slot n)
  b : Config n → I → I → ℂ
  skew : ∀ U i j, b U i j = -b U j i

end XuGap.Measured
namespace XuGap.Measured.External

variable {n : ℕ} [NeZero n] {I : Type} (s : External n I) (R : LinkRotation n)

def Smooth : Prop :=
  ∀ U, WilsonOpen U →
    (∀ i, regularRow R.flow U (fun V => s.f V i)) ∧
    (∀ i, regularRow R.flow U (fun V => s.v V i)) ∧
    (∀ i j, Along R.flow (fun V => s.b V i j) U)

def df (U : Config n) (i : I) : Test (Slot n) :=
  fun j => velocity R.flow (fun V => s.f V i j) U

def dv (U : Config n) (i : I) : Test (Slot n) :=
  fun j => velocity R.flow (fun V => s.v V i j) U

def db (U : Config n) (i j : I) : ℂ :=
  velocity R.flow (fun V => s.b V i j) U

def rows (U : Config n) (l : List I) : Acting (Slot n) :=
  packet ((physicalFrame n).entry (s.f U) (s.v U))
    ((physicalFrame n).joint (s.f U) (s.v U) (s.b U)) l

def value (l : List I) (x : Config n → Bra (Slot n)) (U : Config n) : Bra (Slot n) :=
  (physicalFrame n).observe (s.f U) (s.v U) (s.b U) (x U) l

def tangent (U : Config n) (l : List I) (a da : Bra (Slot n)) : Bra (Slot n) :=
  Jet.dot ((physicalFrame n).jetPacket (s.f U) (s.v U) (s.b U)
    (s.df R U) (s.dv R U) (s.db R U) l (a,da))

def variationWord (l : List I) (x dx : Config n → Bra (Slot n))
    (U : Config n) : Bra (Slot n) :=
  reversal ℂ l.length • s.tangent R U l (x U) (dx U)

omit [NeZero n] in
theorem value_packet (l : List I) (x : Config n → Bra (Slot n)) (U : Config n) :
    s.value l x U = reversal ℂ l.length • s.rows U l (x U) := by
  rw [value,Frame.observe,Frame.ordered_packet]
  rfl

variable {R} {x dx : Config n → Bra (Slot n)}

theorem moving_rows (h : s.Smooth R) (hx : Carried R x dx) (l : List I)
    (U : Config n) (hu : WilsonOpen U) :
    Moving (fun t => s.rows (R.flow.move t U) l (x (R.flow.move t U)))
      (s.tangent R U l (x U) (dx U)) 0 := by
  obtain ⟨hf,hv,hb⟩ := h U hu
  have hm := (physicalFrame n).varying_packet (frame_linear n) (C := charge) rfl
    (f := fun t => s.f (R.flow.move t U)) (r := fun t => s.v (R.flow.move t U))
    (n := fun t => s.b (R.flow.move t U)) (df := s.df R U) (dr := s.dv R U)
    (dn := s.db R U) (fun i j => (hf i j).at_zero) (fun i j => (hv i j).at_zero)
    (fun i j => (hb i j).at_zero) (hx U hu).2 l
  simpa only [rows,tangent,R.flow.zero] using hm

theorem carried (h : s.Smooth R) (hx : Carried R x dx) (l : List I) :
    Carried R (s.value l x) (s.variationWord R l x dx) := by
  intro U hu
  obtain ⟨hf,hv,hb⟩ := h U hu
  constructor
  · exact Span.observe s.f s.v s.b hf hv hb (hx U hu).1 l
  · have hp := (s.moving_rows h hx l U hu).smul (hasDerivAt_const (0:ℝ) (reversal ℂ l.length))
    simpa only [value_packet,variationWord,zero_smul,add_zero] using hp

theorem skew_birth (h : s.Smooth R) (U : Config n) (hu : WilsonOpen U) (i j : I) :
    s.db R U i j = -s.db R U j i := by
  have hb := (h U hu).2.2
  apply (hb i j).at_zero.unique
  exact (hb j i).at_zero.neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => s.skew _ i j)

#print axioms XuGap.Measured.External
#print axioms XuGap.Measured.External.Smooth
#print axioms XuGap.Measured.External.df
#print axioms XuGap.Measured.External.dv
#print axioms XuGap.Measured.External.db
#print axioms XuGap.Measured.External.rows
#print axioms XuGap.Measured.External.value
#print axioms XuGap.Measured.External.tangent
#print axioms XuGap.Measured.External.variationWord
#print axioms XuGap.Measured.External.value_packet
#print axioms XuGap.Measured.External.moving_rows
#print axioms XuGap.Measured.External.carried
#print axioms XuGap.Measured.External.skew_birth

end XuGap.Measured.External
