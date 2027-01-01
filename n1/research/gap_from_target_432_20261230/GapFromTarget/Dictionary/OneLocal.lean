import GapFromTarget.Dictionary.Data
noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F)

private theorem pull_support (h : Test) (x : Space) (hx : x ∈ tsupport (pull h)) :
    pt.symm x ∈ tsupport h := by
  have incl : tsupport (pull h) ⊆ pt.symm ⁻¹' tsupport h := by
    refine closure_minimal ?_ ((isClosed_tsupport h).preimage pt.symm.continuous)
    intro y hy
    exact subset_closure (show pt.symm y ∈ Function.support h from hy)
  exact incl hx

private theorem sep_pull {g h : Test} (sep : Spacelike g h) :
    ∀ x ∈ tsupport (pull h), ∀ y ∈ tsupport (pull g),
      Paper.lorentzForm (x-y) (x-y) < 0 := by
  intro x hx y hy
  have k := sep _ (pull_support g y hy) _ (pull_support h x hx)
  obtain ⟨u,rfl⟩ := pt.surjective x
  obtain ⟨v,rfl⟩ := pt.surjective y
  rw [pt.symm_apply_apply, pt.symm_apply_apply] at k
  simp [spaceSq,Fin.sum_univ_three] at k
  simp [Paper.lorentzForm, Paper.metric, Fin.sum_univ_four, pt_apply, point]
  linarith

include S

/-- The even and odd parts of the second field separately commute and
anticommute with an odd current at spacelike separation. -/
private theorem one_local (J v : V) (odd : o.par J = -J)
    {g h : Test} (sep : Spacelike g h) (ψ : F.domain) :
    F.field J (pull g) (F.field v (pull h) ψ) =
      F.field (o.par v) (pull h) (F.field J (pull g) ψ) := by
  have pp : o.par (o.par v) = v := by
    rw [Ops.par, ← Module.End.mul_apply, ← map_mul]
    have e : ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 := by ext <;> simp
    rw [e]; simp
  have he := S.wightman.local_even (v + o.par v) J _ _ (sep_pull sep)
    (by rw [map_add,pp,add_comm]) ψ
  have ho := S.wightman.local_odd (v - o.par v) J _ _ (sep_pull sep)
    (by rw [map_sub,pp,neg_sub]) odd ψ
  have add (u : F.domain) : F.field (v + o.par v) (pull h) u =
      F.field v (pull h) u + F.field (o.par v) (pull h) u := by
    change S.smeared (v + o.par v) (pull h) u = _
    rw [map_add]; rfl
  have sub (u : F.domain) : F.field (v - o.par v) (pull h) u =
      F.field v (pull h) u - F.field (o.par v) (pull h) u := by
    change S.smeared (v - o.par v) (pull h) u = _
    rw [map_sub]; rfl
  apply smul_right_injective _ (two_ne_zero (α := ℂ))
  simp only [two_smul ℂ]
  calc
    _ = F.field J (pull g) (F.field (v + o.par v) (pull h) ψ) -
        -F.field J (pull g) (F.field (v - o.par v) (pull h) ψ) := by
      rw [add,sub,map_add,map_sub]; abel
    _ = _ := by rw [← he,← ho,add,sub]; abel

theorem one_fixed (J v : V) (odd : o.par J = -J)
    {g k h : Test} (sep : Spacelike (g-k) h) (ψ : F.domain) :
    F.field J (pull g) (F.field v (pull h) ψ) - F.field (o.par v) (pull h) (F.field J (pull g) ψ) =
    F.field J (pull k) (F.field v (pull h) ψ) - F.field (o.par v) (pull h) (F.field J (pull k) ψ) := by
  have sub (u : F.domain) : F.field J (pull (g-k)) u =
      F.field J (pull g) u - F.field J (pull k) u := by
    change S.smeared J (pull (g-k)) u = _
    rw [map_sub,map_sub]; rfl
  have e := S.one_local J v odd sep ψ
  rw [sub,sub,map_sub] at e
  rw [← sub_eq_zero, sub_sub_sub_comm, e, sub_self]

end GapFromTarget.Dictionary.Sector
