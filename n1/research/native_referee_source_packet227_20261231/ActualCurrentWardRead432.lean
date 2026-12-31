import ActualRestrictedCurrent432
import XuGap.ActualFiniteBerezinU01
import LatticeGap.Checks.Expect
import Mathlib.Tactic

/-! The same actual physical current at every reference scale,
at the level of literal bare Raw and actual finite expectation.
Odd current means vanish in the actual undivided polynomial. -/
noncomputable section
namespace ChargeCalibration
open LatticeGap GoT XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Filter Topology
open scoped BigOperators

theorem qRefRaw_add {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι→ℂ) ≃ₗ[ℂ] (ι→ℂ)) (M_inv : ℕ → Module.End ℂ (ι→ℂ))
    (q d : ℕ) (aT aq t h : ℝ) (nF nX : ℕ) (u v : ι→ℂ) :
    qRefRaw P E M_inv q d aT aq t h nF nX (u+v) =
      qRefRaw P E M_inv q d aT aq t h nF nX u +
      qRefRaw P E M_inv q d aT aq t h nF nX v := by
  simp only [qRefRaw_bareRead,qReading,map_add,smul_add]

theorem qRefRaw_smul {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι→ℂ) ≃ₗ[ℂ] (ι→ℂ)) (M_inv : ℕ → Module.End ℂ (ι→ℂ))
    (q d : ℕ) (aT aq t h : ℝ) (nF nX : ℕ) (c : ℂ) (u : ι→ℂ) :
    qRefRaw P E M_inv q d aT aq t h nF nX (c • u) =
      c • qRefRaw P E M_inv q d aT aq t h nF nX u := by
  simp only [qRefRaw_bareRead,qReading,map_smul,smul_smul]
  rw [mul_comm]

/-- Exact same terminal physical current whether propagated from
level zero or decomposed in the standardized q-reference row. -/
theorem actual_current_same_raw {History : Type*} {L a0 : ℝ}
    (A : ActualRestrictedCurrent History L a0) (hL : 0<L) (H : History)
    (q d : ℕ) (μ α : Fin 4) (t h : ℝ) :
    qRefRaw oldOddBasis (A.full H).E7 (fun s => ((A.full H).inverse7 s).toLinearMap)
      q d (A.mesh H (q+d)) (A.mesh H q) t h 1 1
      (currentEmbed (A.full H).E7 μ α (A.coeff H q)) =
    qRefRaw oldOddBasis (A.full H).E7 (fun s => ((A.full H).inverse7 s).toLinearMap)
      0 (q+d) (A.mesh H (q+d)) (A.mesh H 0) t h 1 1
      (currentEmbed (A.full H).E7 μ α (A.u H)) := by
  simp only [qRefRaw_bareRead]
  rw [qReading_comp _ 0 q d _ (A.mesh H q) _ (A.mesh_pos H q) (A.mesh_pos H 0),
    zero_add,A.qReading_current hL H q μ α]

/-- The undivided one-fermion integral is exactly zero on every
configuration, not only when the overlap matrix is invertible. -/
theorem fieldWord_one_zero_actual {n : ℕ} [NeZero n] (U : Config n)
    (m : ℝ) (f : Fin 1→Slot n→ℂ) : fieldWord U m 1 f = 0 := by
  unfold fieldWord
  apply XuGap.ActualFiniteBerezinU01.ordered_odd_zero
  · exact slotCount_ne_zero
  · have hn : slotCount n ≠ 0 := slotCount_ne_zero
    have he : slotCount n % 2 = 0 := by
      simp [slotCount,Nat.mul_mod]
    omega

theorem berezin_row_zero_actual {n : ℕ} [NeZero n] (U : Config n)
    (m : ℝ) (f : Slot n→ℂ) : berezin U m (row f) = 0 := by
  have h := berezin_rows U m (k:=1) (fun _ => f)
  simpa [List.ofFn_succ] using h.trans (fieldWord_one_zero_actual U m (fun _ => f))

/-- Exact finite odd-mean source for curvature times one spinor at
the physical original site. The curvature is a scalar multiplier. -/
theorem bare_odd_pair_zero {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)
    (x : Site n) (ρ σ α : Fin 4) (c : Fin 3) :
    berezin U m (factorAt U x (.curv [] ρ σ,c) * factorAt U x (.gluino [] α,c))=0 := by
  simp only [factorAt,List.foldr_nil,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
    map_smul,berezin_row_zero_actual,smul_zero]

theorem qRefOdd_site_zero
    (E : (LowOddIndex→ℂ) ≃ₗ[ℂ] (LowOddIndex→ℂ))
    (M_inv : ℕ → Module.End ℂ (LowOddIndex→ℂ)) (q d : ℕ)
    (a aq t h : ℝ) (v : LowOddIndex→ℂ)
    {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) (x : Site n) (ha : 0<a) :
    berezin U m ((a:ℂ)^4 • polyAt a U x
      (qRefRaw oldOddBasis E M_inv q d a aq t h 1 1 v)) = 0 := by
  rw [qRefRaw_at_site oldOddBasis E M_inv q d a aq t h 1 1 v U x ha]
  simp [map_sum,map_smul,oldOddBasis,bare_odd_pair_zero]

/-- Since each original microscopic current row is odd, the actual
typed mean subtraction is exactly zero for it. No assumption of
vacuum supersymmetry or unbroken charge at finite volume. -/
theorem qRefCurrent_mean_zero (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (profiles : CalibrationProfile→Test) (k : CurrentKind)
    (μ α : Fin 4) (p : CalibrationProfile) :
    expect (tr.β i N) (tr.m i N) (qRefSlotSmear tr i N q C t h profiles ⟨.current k μ α,p⟩)=0 := by
  unfold expect
  have hz : (fun U => (gaugeDensity (tr.β i N) U : ℂ) *
    berezin U (tr.m i N) (qRefSlotSmear tr i N q C t h profiles ⟨.current k μ α,p⟩)) =
    fun _ => 0 := by
    funext U
    unfold qRefSlotSmear rawSmear qRefTag
    rw [map_sum]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro x _
    rw [smul_comm,map_smul,
      qRefOdd_site_zero C.E7 (fun s => (C.inverse7 s).toLinearMap) q (N-q)
        (tr.a N) (tr.a q) t h _ U (tr.m i N) x (tr.a_pos N),smul_zero]
  rw [hz,integral_zero,zero_div]

end ChargeCalibration

#print axioms ChargeCalibration.actual_current_same_raw
#print axioms ChargeCalibration.fieldWord_one_zero_actual
#print axioms ChargeCalibration.qRefCurrent_mean_zero

namespace ChargeCalibration
open LatticeGap LatticeDag XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

/-- All actual q-reference raw and centered fields are finite sums of
continuous gauge coefficients times fixed fermionic words; the
existing actual Compact.Good theorem supplies their integrability. -/
theorem rawSmear_good_actual (tr : Trajectory) (i N : ℕ) (Q : Raw) (f : Test) :
    rawSmear tr i N Q f ∈ Compact.Good (tr.size i N) := by
  have he : rawSmear tr i N Q f =
      ∑ x, (tr.a N^4:ℂ) • (f (tr.pos i N x) • fun U => polyAt (tr.a N) U x Q) := by
    funext U
    simp [rawSmear,Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Compact.good_poly _ x _))

theorem qRefSlotField_good_actual (tr : Trajectory) (i N q : ℕ)
    (C : ActualMinColumns) (t h : ℝ) (profiles : CalibrationProfile→Test)
    (s : CalibrationSlot) :
    qRefSlotField tr i N q C t h profiles s ∈ Compact.Good (tr.size i N) :=
  (Compact.Good _).sub_mem (rawSmear_good_actual _ _ _ _ _)
    (Compact.good_const _)

theorem qRefWord_good_actual (tr : Trajectory) (i N q : ℕ)
    (C : ActualMinColumns) (t h : ℝ) (profiles : CalibrationProfile→Test)
    (w : CalibrationWord) :
    (fun U => (w.map (fun s => qRefSlotField tr i N q C t h profiles s U)).prod)
      ∈ Compact.Good (tr.size i N) := by
  induction w with
  | nil => simpa using (Compact.good_const (n:=tr.size i N) (1:Obs (tr.size i N)))
  | cons s w ih =>
    change (qRefSlotField tr i N q C t h profiles s *
      (fun U => (w.map (fun s => qRefSlotField tr i N q C t h profiles s U)).prod)) ∈ _
    exact Compact.good_mul (qRefSlotField_good_actual _ _ _ _ _ _ _ _) ih

/-- Literal two-current raw expansion in the full reference row. -/
theorem qRefPhysical_raw_expand (C : ActualMinColumns) (q d : ℕ)
    (aT aq t h : ℝ) (μ α : Fin 4) (z : Plane) :
    qRefRaw oldOddBasis C.E7 (fun s => (C.inverse7 s).toLinearMap)
      q d aT aq t h 1 1 (currentEmbed C.E7 μ α z) =
      z 0 • qRefTag C q d aT aq t h (.current .S μ α) +
      z 1 • qRefTag C q d aT aq t h (.current .T μ α) := by
  have he : currentEmbed C.E7 μ α z =
      z 0 • C.E7 (oddCoord .S μ α) + z 1 • C.E7 (oddCoord .T μ α) := by
    unfold currentEmbed
    change C.E7 (fun p => z 0*oddCoord .S μ α p+z 1*oddCoord .T μ α p) = _
    rw [← map_smul,← map_smul,← map_add]
    rfl
  rw [he,qRefRaw_add,qRefRaw_smul,qRefRaw_smul]
  rfl

/-- Actual linearity of the two finite ordered current slots, with
complex-conjugate coefficients applied only to the reflected slot.
The Good hypotheses are paid for calibration slots above. -/
theorem expect_two_current_expand {n : ℕ} [NeZero n] (β m : ℝ)
    (A B C D Z : Config n → Obs n) (c d e f : ℂ)
    (hA : A ∈ Compact.Good n) (hB : B ∈ Compact.Good n)
    (hC : C ∈ Compact.Good n) (hD : D ∈ Compact.Good n) (hZ : Z ∈ Compact.Good n) :
    expect β m ((c • A+d • B)*(e • C+f • D)*Z) =
      c*e*expect β m (A*C*Z)+c*f*expect β m (A*D*Z)+
      d*e*expect β m (B*C*Z)+d*f*expect β m (B*D*Z) := by
  let AC := A*C*Z
  let AD := A*D*Z
  let BC := B*C*Z
  let BD := B*D*Z
  have hAC : AC ∈ Compact.Good n := Compact.good_mul (Compact.good_mul hA hC) hZ
  have hAD : AD ∈ Compact.Good n := Compact.good_mul (Compact.good_mul hA hD) hZ
  have hBC : BC ∈ Compact.Good n := Compact.good_mul (Compact.good_mul hB hC) hZ
  have hBD : BD ∈ Compact.Good n := Compact.good_mul (Compact.good_mul hB hD) hZ
  have he : (c • A+d • B)*(e • C+f • D)*Z =
      (c*e) • AC+(c*f) • AD+(d*e) • BC+(d*f) • BD := by
    simp only [AC,AD,BC,BD,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
    abel
  rw [he]
  have h1 := (Compact.Good n).smul_mem (c*e) hAC
  have h2 := (Compact.Good n).smul_mem (c*f) hAD
  have h3 := (Compact.Good n).smul_mem (d*e) hBC
  have h4 := (Compact.Good n).smul_mem (d*f) hBD
  rw [Compact.expect_add β m ((Compact.Good n).add_mem ((Compact.Good n).add_mem h1 h2) h3) h4,
    Compact.expect_add β m ((Compact.Good n).add_mem h1 h2) h3,Compact.expect_add β m h1 h2]
  simp only [Compact.expect_smul]
  rfl

end ChargeCalibration

#print axioms ChargeCalibration.qRefSlotField_good_actual
#print axioms ChargeCalibration.qRefPhysical_raw_expand
#print axioms ChargeCalibration.expect_two_current_expand

namespace ChargeCalibration
open LatticeGap GoT Filter Topology
open scoped BigOperators ComplexConjugate

/-- The seven readings are made on the actual finite cutoff history,
not on arbitrary approximants to a limiting abstract number. -/
def finiteReadings (tr : Trajectory) (i q : ℕ) (c : ℕ → ℕ)
    (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
    (profiles : CalibrationProfile → Test) (j : ℕ) : Readings :=
  rawReadings (qRefWordRead tr i (c j) q (columns (c j))
    (t (c j)) (h (c j)) profiles)

theorem finiteReadings_tendsto {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ}
    {base : ActualCalibrationProfiles} {profiles : CalibrationProfile → Test}
    (Q : ActualQRead tr i q c columns t h base profiles) (r : ReadKind) :
    Tendsto (fun j => getReading r (finiteReadings tr i q c columns t h profiles j))
      atTop (𝓝 (getReading r (rawReadings Q.observed))) := by
  simp only [finiteReadings, ← raw_template_read, templateValue, readSum, Function.comp_apply]
  exact tendsto_finset_sum _ (fun p _ => tendsto_const_nhds.mul (Q.limits r p))

/-- Fixed-reference residual form of the actual conservation and
nested Ward source. The two finite bare derivatives are restored
from their stripped tests by the same fixed mesh r; the coefficient a
is the one original action normalization (not fitted separately per q).
The original Ward-contact construction still supplies these limits. -/
structure ActualWardResiduals (p : Frame) (w : Direction) (a : ℝ)
    (v : ℕ → Readings) : Prop where
  conservation : Tendsto (fun j =>
    (↑(p.Λ / p.r) : ℂ) * (w.σ * (v j).S + w.τ * (v j).T)) atTop (𝓝 0)
  action : Tendsto (fun j =>
    (↑((p.Λ / p.r)^2) : ℂ) * flux w (v j) - (↑(a / p.r) : ℂ) * (v j).Z)
    atTop (𝓝 0)

/-- Finite linear combinations preserve the actual selected limit and
give the literal Ward on this exact observed column. -/
theorem ward_of_actual_read {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ}
    {base : ActualCalibrationProfiles} {profiles : CalibrationProfile → Test}
    (Q : ActualQRead tr i q c columns t h base profiles)
    (p : Frame) (w : Direction) (a : ℝ)
    (H : ActualWardResiduals p w a (finiteReadings tr i q c columns t h profiles)) :
    Ward p (rawReadings Q.observed) w a := by
  have hs := finiteReadings_tendsto Q .S
  have ht := finiteReadings_tendsto Q .T
  have hz := finiteReadings_tendsto Q .Z
  have hss := finiteReadings_tendsto Q .SS
  have hst := finiteReadings_tendsto Q .ST
  have hts := finiteReadings_tendsto Q .TS
  have htt := finiteReadings_tendsto Q .TT
  have hcon : Tendsto (fun j => (↑(p.Λ / p.r) : ℂ) *
      (w.σ * (finiteReadings tr i q c columns t h profiles j).S +
       w.τ * (finiteReadings tr i q c columns t h profiles j).T)) atTop
      (𝓝 ((↑(p.Λ / p.r) : ℂ) * (w.σ * (rawReadings Q.observed).S +
       w.τ * (rawReadings Q.observed).T))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul hs).add
      (tendsto_const_nhds.mul ht))
  have hf : Tendsto (fun j => flux w (finiteReadings tr i q c columns t h profiles j))
      atTop (𝓝 (flux w (rawReadings Q.observed))) := by
    unfold flux
    exact (((tendsto_const_nhds.mul hss).add (tendsto_const_nhds.mul hst)).add
      (tendsto_const_nhds.mul hts)).add (tendsto_const_nhds.mul htt)
  have hact : Tendsto (fun j => (↑((p.Λ / p.r)^2) : ℂ) *
      flux w (finiteReadings tr i q c columns t h profiles j) -
      (↑(a / p.r) : ℂ) * (finiteReadings tr i q c columns t h profiles j).Z) atTop
      (𝓝 ((↑((p.Λ / p.r)^2) : ℂ) * flux w (rawReadings Q.observed) -
      (↑(a / p.r) : ℂ) * (rawReadings Q.observed).Z)) :=
    (tendsto_const_nhds.mul hf).sub (tendsto_const_nhds.mul hz)
  constructor
  · exact tendsto_nhds_unique hcon H.conservation
  · exact sub_eq_zero.mp (tendsto_nhds_unique hact H.action)

end ChargeCalibration

#print axioms ChargeCalibration.finiteReadings_tendsto
#print axioms ChargeCalibration.ward_of_actual_read

namespace ChargeCalibration
open LatticeGap GoT Filter Topology
open scoped BigOperators ComplexConjugate

/-- The fixed-level limit of the physical current row, carried by the
same finite inverse columns as the actual bare observations. This is
the data to extract by compactness once at all finite q. -/
structure ActualCurrentBinding (tr : Trajectory) (c : ℕ → ℕ)
    (columns : ℕ → ActualMinColumns) (k : Costs) (A : Chain k) where
  physical : ActualRestrictedCurrent ℕ k.L (tr.a 0)
  same_columns : ∀ j, physical.full j = columns (c j)
  same_mesh : ∀ j q, physical.mesh j q = tr.a q
  frame_mesh : ∀ q, (A.frame q).r = tr.a q
  coeff_limit : ∀ q, Tendsto (fun j => physical.coeff j q) atTop
    (𝓝 (column (A.frame q) (A.dir q)))
  step_limit : ∀ q, Tendsto (fun j => (physical.B j q).toContinuousLinearMap)
    atTop (𝓝 (A.step q))
  spin_limit : ∀ q, Tendsto (fun j => physical.spin j q) atTop (𝓝 (A.frame q).h)
  curvature_limit : ∀ q, Tendsto (fun j => physical.curvature j q) atTop (𝓝 (A.frame q).S)

end ChargeCalibration

namespace ChargeCalibration
open LatticeGap GoT Filter Topology
open scoped BigOperators ComplexConjugate

/-- The original finite physical current coefficients can vary with
cutoff. This residual formula retains both current coefficients and
complex-conjugates exactly the first (reflected) insertion. -/
noncomputable def columnFlux (z : Plane) (v : Readings) : ℂ :=
  conj (z 0) * z 0 * v.SS + conj (z 0) * z 1 * v.ST +
  conj (z 1) * z 0 * v.TS + conj (z 1) * z 1 * v.TT

theorem column_coords (p : Frame) (w : Direction) :
    column p w 0 = (p.Λ : ℂ) * w.σ ∧ column p w 1 = (p.Λ : ℂ) * w.τ := by
  constructor <;> simp [column,vector,Complex.real_smul]

theorem column_flux (p : Frame) (w : Direction) (v : Readings) :
    columnFlux (column p w) v = ((p.Λ : ℂ)^2) * flux w v := by
  rw [columnFlux, (column_coords p w).1, (column_coords p w).2]
  simp only [map_mul,Complex.conj_ofReal,flux]
  ring

structure ActualColumnWardResiduals (r a : ℝ) (z : ℕ → Plane)
    (v : ℕ → Readings) : Prop where
  conservation : Tendsto (fun j =>
    (↑(r⁻¹) : ℂ) * (z j 0 * (v j).S + z j 1 * (v j).T)) atTop (𝓝 0)
  action : Tendsto (fun j =>
    (↑((r⁻¹)^2) : ℂ) * columnFlux (z j) (v j) - (↑(a/r) : ℂ) * (v j).Z)
    atTop (𝓝 0)

/-- Limit of the original cutoff-dependent current; the physical
direction is now the normalized limit of the actual finite rows.
No independent conservation direction is fitted. -/
theorem ward_of_actual_columns {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ}
    {base : ActualCalibrationProfiles} {profiles : CalibrationProfile → Test}
    (Q : ActualQRead tr i q c columns t h base profiles)
    {k : Costs} {A : Chain k} (B : ActualCurrentBinding tr c columns k A) (a : ℝ)
    (H : ActualColumnWardResiduals (A.frame q).r a (fun j => B.physical.coeff j q)
      (finiteReadings tr i q c columns t h profiles)) :
    Ward (A.frame q) (rawReadings Q.observed) (A.dir q) a := by
  let p := A.frame q
  let w := A.dir q
  let z := fun j => B.physical.coeff j q
  let f := finiteReadings tr i q c columns t h profiles
  let v := rawReadings Q.observed
  have h0 : Tendsto (fun j => z j 0) atTop (𝓝 (column p w 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.tendsto _).comp (B.coeff_limit q)
  have h1 : Tendsto (fun j => z j 1) atTop (𝓝 (column p w 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.tendsto _).comp (B.coeff_limit q)
  have hc0 := (Complex.continuous_conj.tendsto _).comp h0
  have hc1 := (Complex.continuous_conj.tendsto _).comp h1
  have hs := finiteReadings_tendsto Q .S
  have ht := finiteReadings_tendsto Q .T
  have hz := finiteReadings_tendsto Q .Z
  have hss := finiteReadings_tendsto Q .SS
  have hst := finiteReadings_tendsto Q .ST
  have hts := finiteReadings_tendsto Q .TS
  have htt := finiteReadings_tendsto Q .TT
  have hcon : Tendsto (fun j => (↑(p.r⁻¹) : ℂ) *
      (z j 0 * (f j).S + z j 1 * (f j).T)) atTop
      (𝓝 ((↑(p.r⁻¹) : ℂ) * (column p w 0 * v.S + column p w 1 * v.T))) :=
    tendsto_const_nhds.mul ((h0.mul hs).add (h1.mul ht))
  have hflux : Tendsto (fun j => columnFlux (z j) (f j)) atTop
      (𝓝 (columnFlux (column p w) v)) := by
    unfold columnFlux
    exact ((((hc0.mul h0).mul hss).add ((hc0.mul h1).mul hst)).add
      ((hc1.mul h0).mul hts)).add ((hc1.mul h1).mul htt)
  have hact : Tendsto (fun j =>
      (↑((p.r⁻¹)^2) : ℂ) * columnFlux (z j) (f j) -
        (↑(a/p.r) : ℂ) * (f j).Z) atTop
      (𝓝 ((↑((p.r⁻¹)^2) : ℂ) * columnFlux (column p w) v -
        (↑(a/p.r) : ℂ) * v.Z)) :=
    (tendsto_const_nhds.mul hflux).sub (tendsto_const_nhds.mul hz)
  have e1 := tendsto_nhds_unique hcon H.conservation
  have e2 := sub_eq_zero.mp (tendsto_nhds_unique hact H.action)
  change Ward p v w a
  constructor
  · rw [(column_coords p w).1,(column_coords p w).2] at e1
    calc
      _ = (↑(p.r⁻¹) : ℂ) * ((p.Λ : ℂ) * w.σ * v.S + (p.Λ : ℂ) * w.τ * v.T) := by
        push_cast
        ring
      _ = 0 := e1
  · rw [column_flux] at e2
    calc
      _ = (↑((p.r⁻¹)^2) : ℂ) * ((p.Λ : ℂ)^2 * flux w v) := by
        push_cast
        ring
      _ = _ := e2

end ChargeCalibration

#print axioms ChargeCalibration.column_flux
#print axioms ChargeCalibration.ward_of_actual_columns
