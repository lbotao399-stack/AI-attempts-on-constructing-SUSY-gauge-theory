import ChargeLimit.HaarInsert

/-! Each exposed coordinate is a link multiplied on the left and
right by functions of the unexposed links only. No commutativity
of the gauge group is used. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

def Away (p : D ↪ E) (U V : Links E) : Prop := ∀ e ∉ range p, U e = V e

structure Chart (D E : Type) where
  slot : D ↪ E
  L : Links E → Links D
  R : Links E → Links D
  left_cont : Continuous L
  right_cont : Continuous R
  fixed : ∀ {U V}, Away slot U V → L U = L V ∧ R U = R V

namespace Chart
variable (C : Chart D E)

def read (U : Links E) : Links D := C.L U * (U ∘ C.slot) * C.R U

def fill (U : Links E) (W : Links D) : Links E :=
  put C.slot U ((C.L U)⁻¹ * W * (C.R U)⁻¹)

lemma read_cont : Continuous C.read :=
  (C.left_cont.mul (continuous_pi fun d => continuous_apply (C.slot d))).mul C.right_cont

lemma fill_cont : Continuous (fun z : Links E × Links D => C.fill z.1 z.2) :=
  (put_continuous C.slot).comp (continuous_fst.prodMk
    ((((C.left_cont.comp continuous_fst).inv).mul continuous_snd).mul
      (C.right_cont.comp continuous_fst).inv))

lemma away (U : Links E) (W : Links D) : Away C.slot (C.fill U W) U :=
  fun _ h => put_away _ _ _ h

lemma read_fill (U : Links E) (W : Links D) : C.read (C.fill U W) = W := by
  obtain ⟨hl,hr⟩ := C.fixed (C.away U W)
  rw [read,hl,hr]
  funext d
  simp only [fill,Pi.mul_apply,Function.comp_apply,put_at,Pi.inv_apply]
  group

lemma fill_read (U : Links E) : C.fill U (C.read U) = U := by
  funext e
  by_cases h : e ∈ range C.slot
  · obtain ⟨d,rfl⟩ := h
    simp only [fill,read,put_at,Pi.mul_apply,Pi.inv_apply,Function.comp_apply]
    group
  exact C.away _ _ _ h

lemma fill_again (U : Links E) (W V : Links D) : C.fill (C.fill U W) V = C.fill U V := by
  obtain ⟨hl,hr⟩ := C.fixed (C.away U W)
  funext e
  by_cases h : e ∈ range C.slot
  · obtain ⟨d,rfl⟩ := h
    rw [fill,put_at,hl,hr,fill,put_at]
  exact (C.away _ _ _ h).trans ((C.away _ _ _ h).trans (C.away _ _ _ h).symm)

end Chart
end ChargeLimit.Haar
