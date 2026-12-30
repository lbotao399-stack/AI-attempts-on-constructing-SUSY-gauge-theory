import SelectedSector.Anchor
import SelectedSector.Roots
import SelectedSector.Eigenspace

/-! Ground-state content of the common A symmetry. The two roots
need not exhaust the multiplicities in the central decomposition. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]


structure Reverses (F : ContinuumFields S.resolution ι) (i : ι) (a : OriginalRealCompactTest) where
  U : H ≃ₗᵢ[ℂ] H
  fixed : U (F.vacuum:H) = F.vacuum
  odd : U (single F i a) = - single F i a

variable {i : ι} {a : OriginalRealCompactTest} {C : Common S F Λ}

theorem Reverses.centered (h : Reverses F i a) :
    ⟪(F.vacuum:H),single F i a⟫_ℂ = 0 := by
  have he := h.U.inner_map_map (F.vacuum:H) (single F i a)
  rw [h.fixed,h.odd,inner_neg_right] at he
  linear_combination -(1/2 : ℂ) * he

include C in
theorem Reverses.zero (h : Reverses F i a) :
    (∫ l, C.rn (single F i a) l ∂C.ν) = 0 := by
  have he := C.read (single F i a) univ MeasurableSet.univ
  simpa only [Measure.restrict_univ,C.P.one,ContinuousLinearMap.one_apply,h.centered] using he

structure Split (C : Common S F Λ) (i : ι) (a : OriginalRealCompactTest) (r : ℂ) where
  pos : Set Λ
  measurable : MeasurableSet pos
  plus : C.ν.real pos = 1/2
  minus : C.ν.real posᶜ = 1/2
  signs : ∀ᵐ l ∂C.ν, (l ∈ pos → C.rn (single F i a) l = r) ∧
    (l ∉ pos → C.rn (single F i a) l = -r)

variable {r : ℂ} (V : Split C i a r)

theorem Split.vectors :
    ‖C.p V.pos F.vacuum‖^2 = 1/2 ∧ ‖C.p V.posᶜ F.vacuum‖^2 = 1/2 ∧
    ⟪C.p V.pos F.vacuum,C.p V.posᶜ F.vacuum⟫_ℂ = 0 ∧
    S.cut 0 (C.p V.pos F.vacuum) = C.p V.pos F.vacuum ∧
    S.cut 0 (C.p V.posᶜ F.vacuum) = C.p V.posᶜ F.vacuum :=
  ⟨(C.mass _ V.measurable).trans V.plus,(C.mass _ V.measurable.compl).trans V.minus,
    C.orthogonal _ V.measurable _ _,C.fixed _ V.measurable,C.fixed _ V.measurable.compl⟩

theorem Split.action (x : H) (hx : S.cut 0 x = x) :
    corner F i a (C.p V.pos x) = r • C.p V.pos x ∧
    corner F i a (C.p V.posᶜ x) = (-r) • C.p V.posᶜ x :=
  ⟨C.eigenspace i a _ V.measurable _ (V.signs.mono fun _ h => h.1) x hx,
   C.eigenspace i a _ V.measurable.compl _ (V.signs.mono fun _ h => h.2) x hx⟩

include V in
theorem Split.both {v : Λ → ℂ} (hv : C.rn (single F i a) =ᵐ[C.ν] v)
    {p : Λ → Prop} (hp : ∀ᵐ l ∂C.ν, p l) :
    ∃ l k, l ≠ k ∧ p l ∧ p k ∧ v l = r ∧ v k = -r := by
  obtain ⟨l,hl,hlp,hle,hlv⟩ := hit_half V.plus (hp.and (hv.and V.signs))
  obtain ⟨k,hk,hkp,hke,hkv⟩ := hit_half V.minus (hp.and (hv.and V.signs))
  exact ⟨l,k,fun h => hk (h ▸ hl),hlp,hkp,hle.symm.trans (hlv.1 hl),hke.symm.trans (hkv.2 hk)⟩

theorem split_of_square {ξ : ℂ} (h : Reverses F i a)
    (hξ : 0 < ξ.re) (hi : ξ.im = 0) (hs : ∀ᵐ l ∂C.ν, (C.rn (single F i a) l)^2 = ξ) :
    Nonempty (Split C i a (Real.sqrt ξ.re : ℂ)) := by
  letI := C.probability
  have h0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hξ).ne'
  obtain ⟨A,hA,hm,hn,he⟩ := balance (C.integrable _) (h.zero (C:=C)) h0
    (hs.mono fun _ hx => (roots hξ hi hx).2)
  exact ⟨⟨A,hA,hm,hn,he⟩⟩

#print axioms XuGap.SelectedSector.Reverses
#print axioms XuGap.SelectedSector.Reverses.centered
#print axioms XuGap.SelectedSector.Reverses.zero
#print axioms XuGap.SelectedSector.Split
#print axioms XuGap.SelectedSector.Split.vectors
#print axioms XuGap.SelectedSector.Split.action
#print axioms XuGap.SelectedSector.Split.both
#print axioms XuGap.SelectedSector.split_of_square
end XuGap.SelectedSector
