import ChargeLimit.LocalMoments
import ChargeLimit.VacuumBounds

/-! A countable family of scalar projection equalities suffices
for a unique vacuum, before the spectral condition is considered. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} (W : SectorBase T)

lemma vacuum_read (w : Word) :
    ⟪omega W,projectedWord W w⟫_ℂ = vacuumNumber (kinBase W) w := by
  unfold projectedWord project
  rw [(translations W).inner_P]
  rfl

lemma sharp_vector (hu : ‖T.vacuum‖ = 1) {w : Word}
    (he : fixedSquare (vacuumNumber (kinBase W)) (ket w) = ‖vacuumNumber (kinBase W) w‖^2) :
    projectedWord W w = vacuumNumber (kinBase W) w • omega W := by
  rw [all_projections W,evaluation_ket] at he
  have hn : ‖omega W‖ = 1 := hu
  change ‖projectedWord W w‖^2 = _ at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),inner_smul_left,vacuum_read,norm_smul,hn,mul_one,he,
    RCLike.re_to_complex,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem sharp_ergodic (hu : ‖T.vacuum‖ = 1) (B : TestFamily)
    (he : ∀ c : B.Code, fixedSquare (vacuumNumber (kinBase W)) (ket (B.decode c)) =
      ‖vacuumNumber (kinBase W) (B.decode c)‖^2) :
    Ergodic (entry (vacuumNumber (kinBase W))) := by
  let V := kinBase W
  let m := vacuumNumber V
  have hw (w : Word) : projectedWord W w = m w • omega W := by
    apply B.extend_word (fun v => projectedWord W v = m v • omega W) _ _ w
    · intro a b l
      have hc : Continuous fun f => m (a ++ (l,f)::b) :=
        (continuous_const (y:=T.vacuum)).inner (𝕜:=ℂ) (continuous_slot W a b l)
      exact isClosed_eq ((project W).continuous.comp (continuous_slot W a b l))
        (hc.smul (continuous_const (y:=omega W)))
    exact fun c => sharp_vector W hu (he c)
  have hs (u : Formal) : project W (evaluation V u) = readSum m u • omega W := by
    induction u using atom_induction with
    | hz => rw [map_zero,map_zero,map_zero,zero_smul]
    | ha _ _ ih ik => rw [map_add,map_add,map_add,ih,ik,add_smul]
    | hs z w =>
      rw [map_smul,map_smul,map_smul,evaluation_ket,read_ket,smul_assoc]
      exact congrArg (z • ·) (hw w)
  intro v ε hε
  have hz : project W (evaluation V (center (entry m) v)) = 0 := by
    rw [center,map_sub,map_sub,hs,map_smul,map_smul,evaluation_ket,← read_gram]
    change _ - _ • projectedWord W [] = 0
    rw [show projectedWord W [] = omega W from (translations W).P_fixed (omega W),sub_self]
  have hg := all_costs W (center (entry m) v)
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hg
  obtain ⟨_,⟨d,hd,rfl⟩,ht⟩ := hg.exists_between (sq_pos_of_pos hε)
  exact ⟨d,hd.2,ht.2⟩

end ChargeLimit.Vacua

namespace ChargeLimit.GNS
open Physical Ordered

theorem LocalMoments.ergodic {m : Word → ℂ} (h : LocalMoments m) (B : TestFamily)
    (he : ∀ c : B.Code, fixedSquare m (ket (B.decode c)) = ‖m (B.decode c)‖^2) :
    Ergodic (entry m) := by
  obtain ⟨T,W,hu,rfl⟩ := h.cyclic
  exact Vacua.sharp_ergodic W hu B he

end ChargeLimit.GNS
