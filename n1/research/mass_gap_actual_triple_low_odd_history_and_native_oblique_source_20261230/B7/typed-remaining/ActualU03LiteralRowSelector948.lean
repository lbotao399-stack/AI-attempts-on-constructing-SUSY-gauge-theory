import XuGap.ActualU03LiteralThresholdIncidence948

/-! Actual primary §10.1 retained-row selector: all candidate physical
plaquettes are retained; chord comparison uses the actual face chord.
The distance function is the stipulated channel's physical distance,
not arbitrarily changed to anchor distance. -/
namespace XuGap.ActualU03LiteralRowSelector948
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualU03TypedSeedRoster948 XuGap.ActualU03LiteralThresholdIncidence948
variable {n:ℕ} [NeZero n]
noncomputable section

def rowKept (t rsel:ℝ)(dist:FlagFace n→ℝ)(Q:Finset (FlagFace n))(U:Config n):Prop:=
  ∀ q∈Q,actualFaceChord U q≤t*Real.exp (dist q/rsel)

theorem actual_failed_row_witness (t δ rsel:ℝ)(dist:FlagFace n→ℝ)
    (Q Sf:Finset (FlagFace n))(U:Config n)(ht:0≤t)(hr:0<rsel)
    (hd:∀ q∈Q,0≤dist q)(hsmall:2*δ*t<t)
    (hdefault:∀ q∉Sf,actualFaceChord U q≤2*δ*t)
    (hfail:¬rowKept t rsel dist Q U):
    ∃ q∈Q,q∈Sf ∧ t<actualFaceChord U q:=by
  classical
  unfold rowKept at hfail
  push_neg at hfail
  obtain ⟨q,hq,hbad⟩:=hfail
  have hh:1≤Real.exp (dist q/rsel):=Real.one_le_exp_iff.mpr (div_nonneg (hd q hq) hr.le)
  have hqbad:t<actualFaceChord U q:=lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hh ht) hbad
  exact ⟨q,hq,(actual_threshold_subset_nondeft t δ U Sf hsmall hdefault)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqbad⟩),hqbad⟩

theorem actual_outside_selector_range (t rsel:ℝ)(dist:FlagFace n→ℝ)
    (Q:Finset (FlagFace n))(U:Config n)(ht:0<t)(hr:0<rsel)
    (hbig:∀ q∉Q,rsel*Real.log (2/t)≤dist q):
    rowKept t rsel dist Q U↔∀ q,actualFaceChord U q≤t*Real.exp (dist q/rsel):=by
  constructor
  · intro hk q
    by_cases hq:q∈Q
    · exact hk q hq
    · have hh:Real.log (2/t)≤dist q/rsel:= (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hbig q hq)
      have he:=Real.exp_le_exp.mpr hh
      rw [Real.exp_log (div_pos (by norm_num) ht)] at he
      have ht2:=mul_le_mul_of_nonneg_left he ht.le
      have hh2: t*(2/t)=2:=by field_simp
      rw [hh2] at ht2
      exact (actual_face_chord_le_two U q).trans ht2
  · intro h q _
    exact h q

end
end XuGap.ActualU03LiteralRowSelector948
#print axioms XuGap.ActualU03LiteralRowSelector948.actual_failed_row_witness
#print axioms XuGap.ActualU03LiteralRowSelector948.actual_outside_selector_range
