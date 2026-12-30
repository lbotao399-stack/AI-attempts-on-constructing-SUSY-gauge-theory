import LatticeGap.Nodes
import XuGap.VacuumSign
import XuGap.ActualU2OriginalDenominator
import XuGap.ActualU1ResidualStageDec30

/-! Node U02 from upstream's theorems, for every trajectory. -/

open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass

theorem LatticeMap.vacuumNonzero (P : LatticeGap.Programme) : P.VacuumNonzero := by
  intro i N
  rcases (P.tr.m_nonneg i N).eq_or_lt with h | h
  · rw [← h]
    exact actualU2_original_denominator_nonzero
      ⟨P.tr.lattice i N, P.tr.a N, P.tr.a_pos N, P.tr.β i N, P.tr.β_nonneg i N⟩
  · intro h0
    have := actual_residual_denominator_positive (n := P.tr.size i N) (P.tr.β i N) (P.tr.m i N)
      (gauge_density_nonnegative _)
      (fun U hU => OriginalMeasure.vacuum_positive _ U (P.tr.lattice i N).even hU _ h)
      (identityConfig _) (identity_gauge_positive _)
    rw [h0] at this
    exact lt_irrefl _ this

