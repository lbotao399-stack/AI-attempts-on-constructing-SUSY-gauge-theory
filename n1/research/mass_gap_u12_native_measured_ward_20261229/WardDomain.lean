import XuGap.WardMeasurement

/-!
# Finite combinations of admissible physical words

It suffices to control the unmeasured words with continuous representatives.
The proof below is algebraic and keeps the full configuration in each factor.
-/

noncomputable section
namespace XuGap.Measured

variable {Ω X R E : Type*} [CommRing R] [AddCommGroup X]
    [AddCommGroup E] [Module R E] {P : Frame R X E}

structure Domain (P : Frame R X E) (Ω : Type*) where
  unit : E
  empty : ∀ z, P.A z unit = 0
  row : (Ω → X) → Prop
  coeff : (Ω → R) → Prop
  row_add : ∀ {g h}, row g → row h → row (fun w => g w + h w)
  row_sub : ∀ {g h}, row g → row h → row (fun w => g w - h w)
  const : ∀ c, coeff (fun _ => c)
  add : ∀ {c d}, coeff c → coeff d → coeff (fun w => c w + d w)
  pair : ∀ {u v}, row u → row v → coeff (fun w => P.k (u w) (v w))

inductive Span (D : Domain P Ω) : (Ω → E) → Prop
  | unit : Span D (fun _ => D.unit)
  | zero : Span D (fun _ => 0)
  | prepend {u x} : D.row u → Span D x → Span D (fun w => P.C (u w) (x w))
  | add {x y} : Span D x → Span D y → Span D (fun w => x w + y w)
  | sub {x y} : Span D x → Span D y → Span D (fun w => x w - y w)
  | smul {c x} : D.coeff c → Span D x → Span D (fun w => c w • x w)

variable {D : Domain P Ω} {x : Ω → E}

theorem Span.neg (hx : Span D x) : Span D (fun w => -(x w)) := by
  simpa only [zero_sub] using (Span.sub (D := D) .zero hx)

theorem Span.erase {v : Ω → X} (hv : D.row v) (hx : Span D x) :
    Span D (fun w => P.A (v w) (x w)) := by
  induction hx with
  | unit => simp only [D.empty]; exact .zero
  | zero => simp only [map_zero]; exact .zero
  | prepend hu hx ih =>
    simp only [P.ac]
    exact .sub (.smul (D.pair hu hv) hx) (.prepend hu ih)
  | add _ _ ih jh => simp only [map_add]; exact .add ih jh
  | sub _ _ ih jh => simp only [map_sub]; exact .sub ih jh
  | smul hc _ ih => simp only [map_smul]; exact .smul hc ih

theorem Span.equation {g h : Ω → X} (hg : D.row g) (hh : D.row h) (hx : Span D x) :
    Span D (fun w => P.equation (g w) (h w) (x w)) :=
  .add (.prepend hh hx) (.erase (D.row_sub hg hh) hx)

theorem Span.marked {I : Type*} (a : Ω → I → R) (u : Ω → List I → E) (l : List I)
    (ha : ∀ i, D.coeff (fun w => a w i))
    (hu : ∀ k : List I, k.length < l.length → Span D (fun w => u w k)) :
    Span D (fun w => mark (a w) (u w) l) := by
  induction l generalizing u with
  | nil => exact .zero
  | cons i l ih =>
    simp only [mark]
    exact .sub (.smul (ha i) (hu l (by simp)))
      (ih (fun w k => u w (i :: k)) fun k h => hu (i :: k) (by simpa))

/-- Closure under the ordered packet even when the linear entries and
all pair coefficients vary over the same links. -/
theorem Span.packet_of {I : Type*} (T : Ω → I → E →ₗ[R] E) (b : Ω → I → I → R)
    (hT : ∀ i y, Span D y → Span D (fun w => T w i (y w)))
    (hb : ∀ i j, D.coeff (fun w => b w i j))
    (hx : Span D x) (l : List I) :
    Span D (fun w => packet (T w) (b w) l (x w)) := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simpa only [packet_empty] using hx
    | cons i l =>
      have h (k : List I) (hk : k.length < l.length) :=
        ih k (show k.length < (i :: l).length by simp; omega)
      simp only [packet_cons]
      exact .add (hT i _ (ih l (show l.length < (i :: l).length by simp)))
        (.marked (fun w => b w i) (fun w k => packet (T w) (b w) k (x w)) l (hb i) h)

theorem Span.observe {I : Type*} (f r : Ω → I → X) (n : Ω → I → I → R)
    (hf : ∀ i, D.row (fun w => f w i)) (hr : ∀ i, D.row (fun w => r w i))
    (hn : ∀ i j, D.coeff (fun w => n w i j)) (hx : Span D x) (l : List I) :
    Span D (fun w => P.observe (f w) (r w) (n w) (x w) l) := by
  simp only [Frame.observe, Frame.ordered_packet]
  apply Span.smul (D.const _)
  apply Span.packet_of (fun w => P.entry (f w) (r w))
    (fun w => P.joint (f w) (r w) (n w)) _ _ hx
  · intro i y hy
    exact .add (.neg (.prepend (hr i) hy)) (.erase (D.row_add (hf i) (hr i)) hy)
  · exact fun i j => D.add (D.pair (hr i) (hf j)) (hn i j)

#print axioms XuGap.Measured.Domain
#print axioms XuGap.Measured.Span
#print axioms XuGap.Measured.Span.neg
#print axioms XuGap.Measured.Span.erase
#print axioms XuGap.Measured.Span.equation
#print axioms XuGap.Measured.Span.marked
#print axioms XuGap.Measured.Span.packet_of
#print axioms XuGap.Measured.Span.observe

end XuGap.Measured
