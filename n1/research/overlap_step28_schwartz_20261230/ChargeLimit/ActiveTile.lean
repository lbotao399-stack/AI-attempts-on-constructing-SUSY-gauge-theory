import ChargeLimit.WeakAction
import ChargeLimit.Connected

/-! If the connected bilinear two-point function is nonzero, at
least one of the two time components of the normalized supercurrent
is nonzero on one specified compact test. Its vacuum vector has
strictly positive expected energy. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Wick
open Cells FromTarget
variable {T : QuantumTheory}

def cell (a : Supersymmetry T) (α : Fin 2) : Op T :=
  (direct (conservation a) α).S 3 (tile standard)

lemma active (W : IsWightman T) (a : Supersymmetry T) (hi : Connected (kin W)) :
    ∃ α, cell a α ≠ 0 := by
  by_contra! hz
  obtain ⟨g,hg,hn⟩ := hi.witness W
  have hs (α) : (opposite (kin W) (conservation a) α).S 3 (tile standard) = 0 := by
    have ha := (currents (kin W) a.z a.y α).adj (tile standard)
    change Adj (cell a α) _ at ha
    rw [hz] at ha
    exact ha.unique (Adj.zero _)
  exact hn (vacuum_of_charges_zero W a _
    (fun α => weak_silent (base W) (direct_limit a α) (a.vacuum α _ rfl).1 (hz α) _ hg)
    (fun α => weak_silent (base W) (opposite_limit (base W) a α)
      (a.vacuum α _ rfl).2 (hs α) _ hg))

def activated (a : Supersymmetry T) (v : T.domain) : ℝ :=
  ∑ α, (‖a.Qstar α v‖^2 + ‖a.Q α v‖^2)

lemma activated_pos (W : IsWightman T) (a : Supersymmetry T) {A : Op T} {r : ℝ}
    (ha : LocalAt T 0 r true A) (hn : A ≠ 0) :
    0 < activated a (A (vacuum (kin W))) := by
  let v := A (vacuum (kin W))
  have hp (α) : 0 ≤ ‖a.Qstar α v‖^2 + ‖a.Q α v‖^2 := by positivity
  refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hp i)) ?_
  intro he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp he.symm
  have hq (α) : a.Q α v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [hz α (Finset.mem_univ _),sq_nonneg ‖a.Qstar α v‖]))
  have hs (α) : a.Qstar α v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [hz α (Finset.mem_univ _),sq_nonneg ‖a.Q α v‖]))
  obtain ⟨z,hz⟩ := vacuum_of_charges_zero W a v hq hs
  have hu : ⟪T.vacuum,(v:T.H)⟫_ℂ = 0 :=
    even_odd (A:=(1:Op T)) (by intro u; simp [sign]) (ha.graded (kin W))
  rw [hz,inner_smul_right,inner_self_eq_norm_sq_to_K,W.vacuum_unit] at hu
  have hzero : z = 0 := by simpa using hu
  exact hn (ha.separating W (Subtype.ext (hz.trans (by simp [hzero]))))

theorem active_energy (W : IsWightman T) (a : Supersymmetry T) (hi : Connected (kin W)) :
    ∃ α, 0 < activated a (cell a α (vacuum (kin W))) := by
  obtain ⟨α,hα⟩ := active W a hi
  exact ⟨α,activated_pos W a (((direct (conservation a) α).odd 3).localAt standard_support) hα⟩

end ChargeLimit.Physical.Wick
