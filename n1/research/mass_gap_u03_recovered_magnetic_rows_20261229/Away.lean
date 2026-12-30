import Recovered.Windows

/-! The separated tests are exactly those unchanged by all sufficiently large masks. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}


def away (h : C(PairBox,ℝ)) : Prop := tsupport h ⊆ distinctSites

theorem mask_supported (k : ℕ) : away (mask k) := by
  have s : tsupport (mask k) ⊆ {x | 1 ≤ (k:ℝ)*chord x} :=
    closure_minimal (fun _ a => (mask_away a).le)
      (isClosed_le continuous_const (continuous_const.mul chord.continuous))
  intro x hx
  exact (chord_distinct _).mp (pos_of_mul_pos_right (zero_lt_one.trans_le (s hx))
    (Nat.cast_nonneg _))

theorem shell_supported (k : ℕ) : away (shell k) := by
  refine Set.Subset.trans ?_ (mask_supported (2*(k+1)))
  rw [←shell_inside k]
  exact tsupport_mul_subset_right (f:=shell k) (g:=mask (2*(k+1)))

theorem enough_mask (a : away h) :
    ∃ k : ℕ, ∀ l ≥ k, mask l * h = h := by
  by_cases n : (tsupport h).Nonempty
  · obtain ⟨x,t,u⟩ := (isClosed_tsupport h).isCompact.exists_isMinOn n chord.continuous.continuousOn
    have p := (chord_distinct x).mpr (a t)
    obtain ⟨k,hk⟩ := exists_nat_gt (2/chord x)
    refine ⟨k,fun l e => ?_⟩
    ext y
    rw [ContinuousMap.mul_apply]
    by_cases b : h y = 0
    · rw [b,mul_zero]
    have z : chord x ≤ chord y := u (subset_tsupport _ b)
    have j : 2 ≤ (l:ℝ)*chord y := ((div_lt_iff₀ p).mp hk).le.trans
      (mul_le_mul (Nat.cast_le.mpr e) z p.le (Nat.cast_nonneg _))
    rw [mask_one j,one_mul]
  refine ⟨0,fun _ _ => ?_⟩
  ext y
  have j : h y = 0 := by by_contra x; exact n ⟨y,subset_tsupport _ x⟩
  rw [ContinuousMap.mul_apply,j,mul_zero]

theorem away_iff : away h ↔ ∃ k, mask k*h = h := by
  constructor
  · intro a
    obtain ⟨k,r⟩ := enough_mask a
    exact ⟨k,r _ le_rfl⟩
  rintro ⟨k,r⟩
  unfold away
  rw [←r]
  exact (tsupport_mul_subset_left (f:=mask k) (g:=h)).trans (mask_supported k)

theorem cut_product (a : Continuous f) (b : Continuous g)
    (d : tsupport f ×ˢ tsupport g ⊆ offPeriods) : away (pairedTest a b) := by
  let v : PairBox → MagCoord × MagCoord := fun x => (x.1.val,x.2.val)
  have c : Continuous v := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have u : tsupport (pairedTest a b) ⊆ v ⁻¹' (tsupport f ×ˢ tsupport g) := by
    apply closure_minimal _ (((isClosed_tsupport _).prod (isClosed_tsupport _)).preimage c)
    intro x hx
    change f x.1.val * g x.2.val ≠ 0 at hx
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx),subset_tsupport _ (right_ne_zero_of_mul hx)⟩
  exact fun _ t => d (u t)

#print axioms XuGap.MagneticGrid.Recovered.away
#print axioms XuGap.MagneticGrid.Recovered.mask_supported
#print axioms XuGap.MagneticGrid.Recovered.shell_supported
#print axioms XuGap.MagneticGrid.Recovered.enough_mask
#print axioms XuGap.MagneticGrid.Recovered.away_iff
#print axioms XuGap.MagneticGrid.Recovered.cut_product

end XuGap.MagneticGrid.Recovered
end
