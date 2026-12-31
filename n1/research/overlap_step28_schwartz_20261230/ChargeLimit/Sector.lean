import ChargeLimit.Covariance
import ChargeLimit.Transformation
import ChargeLimit.Restrict

/-! Sufficient continuum data for the literal Paper.Supersymmetry record.
All identities in LocalLaws concern finite compact insertions. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
  {c : conserved T z y} {Q S : Charge T}

structure LocalLaws (K : Kinematics T) (c : conserved T z y) (w : ℂ) : Prop where
  trace : Cells.trace K z y = 0
  w_ne : w ≠ 0
  bilinear : BilinearLaw c w
  mixed : ∀ α β, ClosureLaw (direct c α) (opposite K c β) (mixedWeight α β)
  zero : ∀ α β, ClosureLaw (direct c α) (direct c β) 0

/-- The witness does not contain a supercharge or a cutoff limit. -/
def LocalSector (K : Kinematics T) : Prop :=
  ∃ (z y w : ℂ) (c : conserved T z y), LocalLaws K c w

def LimitPair.susy (D : WordCore W) (p : LimitPair (kinBase W) c Q S)
    (h : LocalLaws (kinBase W) c w) : Supersymmetry T where
  Q := Q
  Qstar := S
  adjoint := p.adjoint
  algebra α β ψ χ := ((p.plus α).algebra (p.minus β) W D (h.mixed α β) ψ χ).trans
    (momentumForm_mixed W α β ψ χ)
  algebra_zero α β ψ χ := by
    have he := (p.plus α).algebra (p.plus β) W D (h.zero α β) ψ χ
    simpa only [Channel.form,LimitPair.plus,momentumForm,Pi.zero_apply,zero_mul,
      Finset.sum_const_zero] using he
  vacuum := p.vacuum
  covariant := p.weyl D
  z := z
  y := y
  conserved := c
  charge := p.charge
  w := w
  w_ne := h.w_ne
  transformation := p.transformation W.tempered h.bilinear

theorem LocalLaws.realize (D : WordCore W) (h : LocalLaws (kinBase W) c w) :
    ∃ s : Supersymmetry T, s.z = z ∧ s.y = y ∧ s.w = w := by
  obtain ⟨⟨Q,S⟩,p,_⟩ := (Cells.charge_criterion W D c).mpr h.trace
  exact ⟨p.susy D h,rfl,rfl,rfl⟩

theorem LocalSector.sufficient (D : WordCore W) (h : LocalSector (kinBase W)) :
    Nonempty (Supersymmetry T) := by
  obtain ⟨_,_,_,_,hm⟩ := h
  obtain ⟨s,_⟩ := hm.realize D
  exact ⟨s⟩

end ChargeLimit.Physical
