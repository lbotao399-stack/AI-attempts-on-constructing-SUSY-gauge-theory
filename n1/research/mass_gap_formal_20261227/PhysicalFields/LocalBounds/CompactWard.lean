import LocalBounds.WeakPacket
import LocalBounds.FinalFields
/-! The common-domain supersymmetry Ward identity on real compact
tests determines the variation of the regular point form. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {F : PointFamily m Λ} {q : Charges g F.grade}

def Compose.smearVariations (F : PointFamily m Λ) (q : Charges g F.grade) : Prop :=
  ∀ a z w, ∃ b, ∀ f : hookTests.compact,
    (F.read g q.positive hookTests b f).act =
      D3.realCharge q.physical z w * (F.read g q.positive hookTests a f).act -
        Continuum.sign (F.parity a) •
          ((F.read g q.positive hookTests a f).act * D3.realCharge q.physical z w)

theorem Compose.variations_from_tests (reg : regularOnCore F)
    (loc : F.Local g q.positive hookTests) (ward : smearVariations F q) :
    rawVariations F q := by
  intro a z w
  obtain ⟨b,hb⟩ := ward a z w
  refine ⟨b,fun u v => ?_⟩
  let Q := D3.realCharge q.physical z w
  have left := weak_label (q:=q) reg loc Packet.standard a (Q u) v
  have right := weak_label (q:=q) reg loc Packet.standard a u (Q v)
  refine tendsto_nhds_unique (weak_label (q:=q) reg loc Packet.standard b u v)
    ((left.sub (right.const_mul (Continuum.sign (F.parity a)))).congr' ?_)
  filter_upwards with n
  rw [hb,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,
    inner_sub_right,inner_smul_right,← D3.charge_sym q.physical z w]

theorem Compose.variations_iff (reg : regularOnCore F)
    (loc : F.Local g q.positive hookTests) :
    rawVariations F q ↔ smearVariations F q := by
  refine ⟨fun h a z w => ?_,variations_from_tests reg loc⟩
  exact (F.build g q.positive hookTests loc).variations q
    (point_variations (F:=F) (q:=q) (loc:=loc) h) a z w

#print axioms XuGap.Compose.variations_from_tests
#print axioms XuGap.Compose.variations_iff
end XuGap
