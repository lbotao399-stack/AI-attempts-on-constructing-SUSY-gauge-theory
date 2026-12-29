import XuGap.WardMotion

/-!
# Differentiate every position and every shared scalar contact

The value and the derivative follow one and the same finite recurrence.
No freeness of the incidence labels or independence of the paths is used.
-/

noncomputable section
namespace XuGap.Measured.Moving

open TrivSqZeroExt
variable {E I : Type*} [AddCommGroup E] [Module ℂ E] {z : ℝ}

theorem marked {a : ℝ → I → ℂ} {da : I → ℂ}
    (ha : ∀ i, HasDerivAt (fun t => a t i) (da i) z)
    (u : ℝ → List I → E) (v : List I → Jet E) (l : List I)
    (hv : ∀ k : List I, k.length < l.length → Jet.value (v k) = u z k)
    (hu : ∀ k : List I, k.length < l.length → Moving (fun t => u t k) (Jet.dot (v k)) z) :
    Moving (fun t => mark (a t) (u t) l)
      (Jet.dot (mark (R := DualNumber ℂ) (fun i => ((a z i, da i) : DualNumber ℂ)) v l)) z := by
  induction l generalizing u v with
  | nil => exact fixed (0 : E)
  | cons i l ih =>
    have hh := (hu l (by simp)).smul (ha i)
    have ht := ih (fun t k => u t (i :: k)) (fun k => v (i :: k))
      (fun k h => hv (i :: k) (by simpa)) (fun k h => hu (i :: k) (by simpa))
    have hs := hh.sub ht
    rw [← hv l (by simp)] at hs
    exact hs

theorem packet_path {T : ℝ → I → E →ₗ[ℂ] E} {dT : I → E →ₗ[ℂ] E}
    {a : ℝ → I → I → ℂ} {da : I → I → ℂ}
    (hT : ∀ i y, Moving (fun t => T t i y) (dT i y) z)
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (da i j) z)
    {x : ℝ → E} {dx : E} (hx : Moving x dx z) (l : List I) :
    Moving (fun t => packet (T t) (a t) l (x t))
      (Jet.dot (packet (fun i => Jet.lift (T z i) (dT i))
        (fun i j => ((a z i j, da i j) : DualNumber ℂ)) l ((x z,dx) : Jet E))) z := by
  let V := fun k : List I => packet (fun i => Jet.lift (T z i) (dT i))
    (fun i j => ((a z i j, da i j) : DualNumber ℂ)) k ((x z,dx) : Jet E)
  have value (k : List I) : Jet.value (V k) = packet (T z) (a z) k (x z) :=
    (Jet.flow ℂ E).value_packet (fun i => Jet.lift (T z i) (dT i)) (T z)
      (fun i j => ((a z i j, da i j) : DualNumber ℂ)) (fun _ _ => rfl) (x z,dx) k
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simpa only [packet_empty] using hx
    | cons i l =>
      have h (k : List I) (hk : k.length < l.length) :=
        ih k (show k.length < (i :: l).length by simp; omega)
      have hm := marked (a := fun t => a t i) (ha i)
        (fun t k => packet (T t) (a t) k (x t)) V l (fun k _ => value k) h
      have ht := (ih l (show l.length < (i :: l).length by simp)).act
        (A := fun t => T t i) (dA := dT i) (hT i)
      simp only [packet_cons,Jet.dot_add,Jet.dot_lift]
      rw [show Jet.value _ = packet (T z) (a z) l (x z) from value l]
      exact ht.add hm

#print axioms XuGap.Measured.Moving.marked
#print axioms XuGap.Measured.Moving.packet_path

end XuGap.Measured.Moving
