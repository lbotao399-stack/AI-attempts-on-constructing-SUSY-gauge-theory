import ChargeLimit.PacketControl
import ChargeLimit.HeatDetermination

/-! Localize a finite signed correlation by multiplication with a
separated mask. The resulting joint functional is separately linear
and continuous by finite evaluation alone. -/
noncomputable section
open Paper MeasureTheory Filter Set SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ}

def atPoint (x : X) : Test →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ X ℂ)

lemma finite_slots {ι : Type} [Fintype ι] (x : ι → Points k) (c : ℂ) (w : ι → ℂ)
    (p : 𝓢(Points k,ℂ)) :
    Ordered.Separate (fun f => ∑ a, c * multiply p (packetTest f) (x a) * w a) := by
  intro f i
  let d (a : ι) := c * p (x a) * (∏ j ∈ Finset.univ.erase i, f j (x a j)) * w a
  refine ⟨∑ a, d a • atPoint (x a i),?_⟩
  funext φ
  rw [sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_apply,smul_eq_mul,multiply_apply]
  change d a * φ (x a i) = c * (p (x a) * ∏ j, Function.update f i φ j (x a j)) * w a
  rw [insert_factor]
  unfold d
  ring

lemma packet_mul (g f : Fin k → Test) :
    multiply (packetTest g) (packetTest f) = packetTest (fun i => multiply (g i) (f i)) := by
  ext x
  rw [multiply_apply]
  change (∏ i, g i (x i)) * (∏ i, f i (x i)) = ∏ i, multiply (g i) (f i) (x i)
  simp only [multiply_apply,Finset.prod_mul_distrib]

variable (L : Regulators) (l : Fin k → Paper.Field) (g : Fin k → Test)

def localized (n : ℕ) : Joint k :=
  (L.functional l n).comp (multiply (packetTest g))

lemma localized_slotted (n : ℕ) : Slotted (localized L l g n) := by
  let u (x : Fin k → Lattice (L.N n)) : Points k := fun j => position (L.a n) (x j)
  let w (x : Fin k → Lattice (L.N n)) := expectation (L.β n) L.c fun U =>
    (List.ofFn fun j => ∑ m, L.Z n (l j) m • latticeField (x j) U m).prod
  exact finite_slots u ((L.a n : ℂ)^(4*k)) w (packetTest g)

lemma localized_packet (n : ℕ) (f : Fin k → Test) :
    localized L l g n (packetTest f) =
      L.correlation l (packetTest (fun i => multiply (g i) (f i))) n := by
  rw [localized,ContinuousLinearMap.comp_apply,packet_mul]
  rfl

end ChargeLimit.Heat
