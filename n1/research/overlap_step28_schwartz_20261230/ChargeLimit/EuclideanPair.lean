import ChargeLimit.ReflectedWave

/-! The two native Euclidean observables used below. In the second
one the reversed conjugate pair is translated by t to the later side.
Both observables include the literal unnormalized profiles. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Ordered
open Tubes
variable {k : ℕ} {f g : Test} {t : ℝ}

lemma packet_support {u : Fin k → Test} {x : Points k}
    (hx : x ∈ tsupport (packetTest u)) (i : Fin k) : x i ∈ tsupport (u i) := by
  refine closure_minimal (t:=(fun y : Points k => y i) ⁻¹' tsupport (u i)) ?_
    ((isClosed_tsupport _).preimage (continuous_apply i)) hx
  intro y hy
  exact subset_tsupport (u i) ((Finset.prod_ne_zero_iff.mp
    (show (∏ j, u j (y j)) ≠ 0 from hy)) i (Finset.mem_univ _))

def pairLabels : Fin 2 → Paper.Field := ![.bilinear false,.bilinear true]

def squareLabels : Fin 4 → Paper.Field :=
  ![.bilinear false,.bilinear true,.bilinear false,.bilinear true]

lemma pair_factor : factor pairLabels = 1 := by
  simp [factor,Fin.prod_univ_two,pairLabels,timeFactor]

lemma square_factor : factor squareLabels = 1 := by
  simp [factor,Fin.prod_univ_succ,squareLabels,timeFactor]

def twoSlots (f g : Test) : Fin 2 → Test := ![f,g]

def fourSlots (t : ℝ) (f g : Test) : Fin 4 → Test :=
  ![advance t (reflect g),advance t (reflect f),f,g]

def Data.euclideanPair (D : Data) (f g : Test) :=
  D.get pairLabels (packetTest (twoSlots f g))

def Data.reflectedSquare (D : Data) (t : ℝ) (f g : Test) :=
  D.get squareLabels (packetTest (fourSlots t f g))

structure PairOrder (f g : Test) : Prop where
  left : HasCompactSupport (⇑f)
  right : HasCompactSupport (⇑g)
  after : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, y 3 < x 3

def Gap (t : ℝ) (f : Test) : Prop := ∀ x ∈ tsupport f, 2 * x 3 < t

namespace PairOrder
variable (h : PairOrder f g)
include h

lemma compact2 (j) : HasCompactSupport (⇑(twoSlots f g j)) := by
  fin_cases j
  · exact h.left
  · exact h.right

lemma compact4 (t : ℝ) (j) : HasCompactSupport (⇑(fourSlots t f g j)) := by
  fin_cases j
  · exact advance_compact t (reflect_compact h.right)
  · exact advance_compact t (reflect_compact h.left)
  · exact h.left
  · exact h.right

lemma ordered2 : TimeOrdered (packetTest (twoSlots f g)) := by
  refine ⟨packet_compact h.compact2,fun x hx => ?_⟩
  suffices StrictAnti (fun j => x j 3) from fun _ _ hij => this hij
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i
  exact h.after _ (packet_support hx 0) _ (packet_support hx 1)

lemma ordered4 (ht : Gap t f) : TimeOrdered (packetTest (fourSlots t f g)) := by
  refine ⟨packet_compact (h.compact4 t),fun x hx => ?_⟩
  have hx0 : x 0 ∈ tsupport (advance t (reflect g)) := packet_support hx 0
  have hx1 : x 1 ∈ tsupport (advance t (reflect f)) := packet_support hx 1
  have hx2 : x 2 ∈ tsupport f := packet_support hx 2
  have hx3 : x 3 ∈ tsupport g := packet_support hx 3
  have ha := reflect_support (advance_support hx0)
  have hb := reflect_support (advance_support hx1)
  have he := h.after _ hb _ ha
  have hu := ht _ hb
  have hv := ht _ hx2
  simp only [theta_time,PiLp.sub_apply,tick_time] at he hu
  suffices StrictAnti (fun j => x j 3) from fun _ _ hij => this hij
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i
  · change x 1 3 < x 0 3
    linarith
  · change x 2 3 < x 1 3
    linarith
  · exact h.after _ hx2 _ hx3

end PairOrder
end ChargeLimit.Ordered
