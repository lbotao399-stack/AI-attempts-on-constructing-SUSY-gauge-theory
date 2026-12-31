import SectorGap.SpinorTurn
import SectorGap.ChargeKernel

/-!
# Vacuum kernel of every nonzero real spinor

A vector in a single maximal domain is cut before any use of the
smooth algebra or of Lorentz covariance. The limit only uses strong
convergence of the Hamiltonian cuts and the bounded vacuum projection.
-/

noncomputable section
open Filter XuGap GoT GoT.Ward
open scoped InnerProductSpace LinearPMap Topology

namespace SectorGap.Charges

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (X : ContinuumSector S L ι)

theorem direction_preserve (z : Fin 2 → ℂ) (e : ℝ) (he : 0 ≤ e)
    (v : S.resolution.smooth) (hv : S.cut e v = (v : H)) :
    S.cut e (direction X.fields.susy z v) = (direction X.fields.susy z v : H) := by
  simp only [direction,LinearMap.add_apply,Submodule.coe_add,map_add,
    preserve X _ _ e he v hv]

theorem direction_cut (z : Fin 2 → ℂ) {x : H}
    (a : x ∈ (blend X.fields.susy z)†.domain) (n : ℕ) :
    (direction X.fields.susy z (cutVector X n x) : H) =
      S.cut n ((blend X.fields.susy z)† ⟨x,a⟩) :=
  Essential.project (R := blend X.fields.susy z) X.fields.susy.dense (direction_sym X.fields.susy z)
    (S.cut n) (S.cut_band n).hermitian (S.cut_band n).idem
    (X.energy.domain n (Nat.cast_nonneg _)) (direction_preserve X z n (Nat.cast_nonneg _))
    ⟨x,a⟩

theorem vacuum_direction (z : Fin 2 → ℂ) {x : H}
    (h : x = ⟪(X.fields.vacuum : H),x⟫_ℂ • (X.fields.vacuum : H)) :
    ∃ a : x ∈ (blend X.fields.susy z)†.domain,
      (blend X.fields.susy z)† ⟨x,a⟩ = 0 := by
  let v := ⟪(X.fields.vacuum : H),x⟫_ℂ • X.fields.vacuum
  have e : (v : H) = x := h.symm
  rw [← e]
  have inc := (all_directions X z).2.1
  refine ⟨inc.1 v.property,(LinearPMap.apply_comp_inclusion inc v).symm.trans ?_⟩
  change (direction X.fields.susy z v : H) = 0
  simp [v,direction,vacuum]

end

variable {T : Theory} (M : Model T)

/-- One closed real charge suffices. In particular the common first
energy moment need not be assumed for the candidate zero vector. -/
theorem single_kernel (h : SYM T) (z : Fin 2 → ℂ) (hz : z ≠ 0) (x : T.H) :
    (∃ a : x ∈ (blend M.Z.fields.susy z)†.domain,
      (blend M.Z.fields.susy z)† ⟨x,a⟩ = 0) ↔
    x = ⟪(T.Ω : T.H),x⟫_ℂ • (T.Ω : T.H) := by
  rw [← M.vacuum]
  refine ⟨?_,vacuum_direction M.Z z⟩
  rintro ⟨a,ha⟩
  have one (n : ℕ) : Graph M.Z (M.J.cut n x) 0 := by
    let v := cutVector M.Z n x
    have k : direction M.Z.fields.susy z v = 0 := by
      apply Subtype.ext
      rw [show v = cutVector M.Z n x from rfl,direction_cut M.Z z a,ha,map_zero,Submodule.coe_zero]
    have p := full_kernel M h hz k
    have q (i : Fin 2) (b : Bool) : axis M.Z.fields.susy i (phase b) v = 0 := by
      simp [axis,(p i).1,(p i).2]
    simpa only [q,Submodule.coe_zero,Pi.zero_def] using core M.Z v
  have t := M.J.cut_tendsto x
  exact tendsto_nhds_unique t
    (((tendsto_const_nhds.inner t).smul tendsto_const_nhds).congr' (Eventually.of_forall fun n =>
      ((no_gap_kernel M.Z _).mp (one n)).symm))

end SectorGap.Charges

#print axioms SectorGap.Charges.direction_cut
#print axioms SectorGap.Charges.vacuum_direction
#print axioms SectorGap.Charges.single_kernel
