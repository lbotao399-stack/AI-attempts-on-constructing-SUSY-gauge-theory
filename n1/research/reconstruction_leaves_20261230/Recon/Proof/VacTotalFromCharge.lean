import Recon.Proof.VacTools
import LatticeDag.Split.Charges.Supply
import GoT.Sanity
/-! Node `TotalFromCharge`: the total variation of a word is the vacuum value of its graded commutator with the localized charge.
For labels with a parity this is zero by `ChargeVacuum` (odd words) and `OddWord` (even words); the general case is the sum over the even and odd parts of the labels. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi LatticeDag.Action

namespace Recon.Vac
namespace Total
variable {T : Theory}

theorem ev_add (A B : Module.End ℂ T.U.smooth) : ev T (A + B) = ev T A + ev T B := by simp [ev, inner_add_right]

theorem ev_sub (A B : Module.End ℂ T.U.smooth) : ev T (A - B) = ev T A - ev T B := by simp [ev, inner_sub_right]

theorem flipW_append (l l' : Word T.L) : flipW (l ++ l') = flipW l ++ flipW l' := by simp [flipW]

theorem flipW_cons (V : T.L) (g : Test) (l : Word T.L) : flipW ((V, g) :: l) = (T.par V, g) :: flipW l := rfl

/-- The graded commutator with a word. -/
def com (K : Module.End ℂ T.U.smooth) (l : Word T.L) : Module.End ℂ T.U.smooth := K * wop T l - wop T (flipW l) * K

/-- Telescoping: the vacuum value of the graded commutator is the total variation. -/
theorem tele {K : Module.End ℂ T.U.smooth} {δ : Module.End ℂ T.L} (l : Word T.L)
    (h : ∀ p ∈ l, ∀ V, K * T.field V p.2 - T.field (T.par V) p.2 * K = T.field (δ V) p.2) (pre : Word T.L) :
    ev T (wop T pre * com K l) = varied δ (vev T) pre l := by
  induction l generalizing pre with
  | nil => simp [com, flipW, wop, varied, ev]
  | cons p l ih =>
    obtain ⟨V, g⟩ := p
    have a := h (V, g) List.mem_cons_self V
    rw [varied, ← ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    have s : wop T pre * com K ((V, g) :: l) = wop T (pre ++ (δ V, g) :: l) + wop T (pre ++ [(T.par V, g)]) * com K l := by
      simp only [com, flipW_cons, wop_append, wop_cons, ← a, show wop T ([] : Word T.L) = 1 from rfl, mul_one, mul_sub, sub_mul, mul_assoc]
      abel
    rw [s, ev_add]; rfl

theorem parity_append {b b' : Bool} {l l' : Word T.L} (h : Parity T b l) (h' : Parity T b' l') : Parity T (xor b b') (l ++ l') := by
  induction h with
  | nil => simpa using h'
  | even e _ ih => exact .even e ih
  | odd e _ ih => simpa using Parity.odd e ih

theorem com_add (K : Module.End ℂ T.U.smooth) (pre l : Word T.L) (a b : T.L) (g : Test) :
    com K (pre ++ (a + b, g) :: l) = com K (pre ++ (a, g) :: l) + com K (pre ++ (b, g) :: l) := by
  simp only [com, flipW_append, flipW_cons, wop_append, wop_cons, map_add, LinearMap.add_apply]
  noncomm_ring

/-- It is enough to know the graded commutator with words of even and odd labels. -/
theorem split (K : Module.End ℂ T.U.smooth) (S : Test → Prop) (h : ∀ (b : Bool) (l : Word T.L), (∀ p ∈ l, S p.2) → Parity T b l → ev T (com K l) = 0)
    (l : Word T.L) (hl : ∀ p ∈ l, S p.2) (b : Bool) (pre : Word T.L) (hp : ∀ p ∈ pre, S p.2) (q : Parity T b pre) : ev T (com K (pre ++ l)) = 0 := by
  induction l generalizing b pre with
  | nil => rw [List.append_nil]; exact h b pre hp q
  | cons p l ih =>
    obtain ⟨V, g⟩ := p
    obtain ⟨u, w, rfl, hu, hw⟩ := Ordered.split_par V
    have sg : S g := hl _ List.mem_cons_self
    have m (V' : T.L) : ∀ p ∈ pre ++ [(V', g)], S p.2 := by
      intro p hp'
      rcases List.mem_append.1 hp' with c | c
      · exact hp p c
      · rw [List.mem_singleton.1 c]; exact sg
    have ih' := ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have x := ih' _ (pre ++ [(u, g)]) (m u) (parity_append q (.even hu .nil))
    have y := ih' _ (pre ++ [(w, g)]) (m w) (parity_append q (.odd hw .nil))
    rw [List.append_assoc, List.singleton_append] at x y
    rw [com_add, ev_add, x, y, add_zero]

/-- One diamond for all tests of a word. -/
theorem diamond (l : Word T.L) (hl : ∀ p ∈ l, HasCompactSupport p.2) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ p ∈ l, InDiamond ρ p.2 := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨ρ, h0, h⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨σ, k⟩ := WardProof.inDiamond_of_compact p.2 (hl p List.mem_cons_self)
    refine ⟨max ρ σ, le_max_of_le_left h0, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact fun x hx => (k x hx).trans_le (le_max_right _ _)
    · exact fun x hx => (h q hq x hx).trans_le (le_max_left _ _)

end Total

open Total in
theorem totalFromCharge : ChargeVacuum → OddWord → TotalFromCharge := by
  intro cv ow T hf hl hr ez sp α oJ oJb st var l cl
  obtain ⟨ρ, h0, hρ⟩ := diamond l cl
  have tl (f : Test) (r : ℝ) (hr' : 2 * ρ + 1 < r) (hf' : ChargeProfile 1 r f) (l' : Word T.L) (hl' : ∀ p ∈ l', InDiamond ρ p.2) :
      ev T (com (T.field (T.J 0 α) f) l') = varied (T.δ α) (vev T) [] l' := by
    rw [← tele l' (fun p hp V => var V p.2 f ρ 1 r (hl' p hp) hr' hf') []]
    simp [wop]
  have ch : Charge T (T.J 0 α) (T.Jb 0 α) := ⟨oJ, oJb, st, fun g f ρ τ r a b c => ez α 0 α g f ρ τ r a b c⟩
  obtain ⟨f, hf'⟩ := exists_profile (2 * ρ + 2) (by positivity)
  have big : 2 * ρ + 1 < 2 * ρ + 2 := by linarith
  rw [← tl f _ big hf' l hρ]
  refine split _ (fun g => HasCompactSupport g ∧ InDiamond ρ g) (fun b w hw p => ?_) l (fun p hp => ⟨cl p hp, hρ p hp⟩) false [] (by simp) .nil
  cases b with
  | true =>
    rw [tl f _ big hf' w fun p hp => (hw p hp).2]
    refine cv T hf hl sp _ _ ch w (fun p hp => (hw p hp).1) p _ (2 * ρ + 2) fun f' r hr' pf => ?_
    rw [← tl f' r (by linarith) pf w fun p hp => (hw p hp).2, com, flip p]
    simp
  | false =>
    have a := ow T hf hr _ (parity_append (.odd (g := f) oJ .nil) p)
    have b := ow T hf hr _ (parity_append p (.odd (g := f) oJ .nil))
    have a' : ev T (T.field (T.J 0 α) f * wop T w) = 0 := a
    have b' : ev T (wop T w * T.field (T.J 0 α) f) = 0 := by
      rw [show wop T w * T.field (T.J 0 α) f = wop T (w ++ [(T.J 0 α, f)]) by simp [wop]]
      exact b
    rw [com, flip p, ev_sub, a']
    simp [b']

example : ChargeVacuum → OddWord → TotalFromCharge := totalFromCharge

end Recon.Vac
