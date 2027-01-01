import ActualCalibrationRawRoster432
import LatticeGap.Checks.Expect
import Mathlib.Tactic

/-! Literal q-reference inverse-column lift in the original low weights.
The typed Raw renormalization has NO constant term. The deterministic
fine centered-letter contact is killed by Renormalization.field's
exact mean subtraction, separately from the raw polynomial lift. -/
noncomputable section
open scoped BigOperators Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 MeasureTheory

namespace ChargeCalibration

/-- Old field order centered covariance differs from full by C^-1.
The color-contracted same-site pair carries this exact constant. -/
def oldPairContact (α β : Fin 4) : ℂ := 3 * (-chargeSpin) α β

theorem oldPairContact_B1 : oldPairContact 0 1 = 3 := by
  norm_num [oldPairContact,chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four]

theorem oldPairContact_B2 : oldPairContact 2 3 = -3 := by
  norm_num [oldPairContact,chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four]

/-- This is an equality of the actual normalized finite lattice mean.
The added scalar may depend on cutoff, label and profile but not U. -/
theorem expect_add_constant_actual {n : ℕ} [NeZero n] (β m : ℝ)
    (hden : denominator (n := n) β m ≠ 0) (F : Config n → Obs n) (c : ℂ)
    (hF : Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (F U)) (linkMeasure n))
    (h1 : Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (1:Obs n)) (linkMeasure n)) :
    expect β m (fun U => F U + algebraMap ℂ (Obs n) c) = expect β m F + c := by
  have hc : Integrable (fun U => c * ((gaugeDensity β U : ℂ) * berezin U m (1:Obs n)))
      (linkMeasure n) := h1.const_mul c
  have he : (fun U => (gaugeDensity β U : ℂ) *
      berezin U m (F U + algebraMap ℂ (Obs n) c)) =
      (fun U => (gaugeDensity β U : ℂ) * berezin U m (F U) +
        c * ((gaugeDensity β U : ℂ) * berezin U m (1:Obs n))) := by
    funext U
    rw [map_add,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul]
    ring
  calc
    _ = expect β m F + c * expect (n:=n) β m (fun _ => 1) := by
      unfold expect
      rw [he,integral_add hF hc,integral_const_mul]
      ring
    _ = _ := by rw [expect_one β m hden,mul_one]

/-- The actual typed mean subtraction removes the centered-letter
contact exactly, without adding a constant to polyDim. -/
theorem mean_subtract_contact {n : ℕ} [NeZero n] (β m : ℝ)
    (hden : denominator (n:=n) β m ≠ 0) (F : Config n → Obs n) (c : ℂ)
    (hF : Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (F U)) (linkMeasure n))
    (h1 : Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (1:Obs n)) (linkMeasure n))
    (U : Config n) :
    F U + algebraMap ℂ (Obs n) c -
      algebraMap ℂ (Obs n) (expect β m (fun U => F U + algebraMap ℂ (Obs n) c)) =
    F U - algebraMap ℂ (Obs n) (expect β m F) := by
  rw [expect_add_constant_actual β m hden F c hF h1,map_add]
  abel

/-- Exact physical factor cancellation for arbitrary pair weight.
The actual original bare array has no physical a^4 factor by itself;
the typed physical smear does. -/
theorem pairWeight_cancel (a : ℝ) (ha : 0 < a) (l r : Letter) (w : ℝ)
    (hw : (l.weight:ℝ)/2 + (r.weight:ℝ)/2 = w) :
    (a:ℂ)^4 * ((a^(w-4):ℝ):ℂ) *
      ((a^(-(l.weight:ℝ)/2):ℝ):ℂ) *
      ((a^(-(r.weight:ℝ)/2):ℝ):ℂ) = 1 := by
  have hr : a^4 * a^(w-4) * a^(-(l.weight:ℝ)/2) *
      a^(-(r.weight:ℝ)/2) = 1 := by
    calc
      _ = a^(4:ℝ) * a^(w-4) * a^(-(l.weight:ℝ)/2) *
        a^(-(r.weight:ℝ)/2) := by rw [Real.rpow_natCast]
      _ = a^(4+(w-4)+(-(l.weight:ℝ)/2)+(-(r.weight:ℝ)/2)) := by
        rw [Real.rpow_add ha,Real.rpow_add ha,Real.rpow_add ha]
      _ = 1 := by
        rw [show 4+(w-4)+(-(l.weight:ℝ)/2)+(-(r.weight:ℝ)/2)=0 by linarith,Real.rpow_zero]
  exact_mod_cast hr

theorem pair_units_at_site {n : ℕ} [NeZero n] (a : ℝ) (ha : 0 < a)
    (U : Config n) (x : Site n) (l r : Letter) (w : ℝ)
    (hw : (l.weight:ℝ)/2 + (r.weight:ℝ)/2 = w) :
    (a:ℂ)^4 • polyAt a U x (((a^(w-4):ℝ):ℂ) • colorDotRaw l r) =
      ∑ c : Fin 3, factorAt U x (l,c) * factorAt U x (r,c) := by
  unfold colorDotRaw
  rw [Finset.smul_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_smul,map_mul,polyAt,FreeAlgebra.lift_ι_apply,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp_rw [← mul_assoc]
  rw [pairWeight_cancel a ha l r w hw,one_smul]

/-- Actual minimal pair basis, with no constant and no profile derivative. -/
structure MinPairBasis (ι : Type*) where
  left right : ι → Letter
  halfWeight : ℕ
  sameWeight : ∀ p, (left p).weight + (right p).weight = halfWeight

def oldEvenBasis : MinPairBasis LowEvenIndex where
  left p := .gluino [] p.1.1
  right p := .gluino [] p.1.2
  halfWeight := 6
  sameWeight := fun _ => rfl

def oldOddBasis : MinPairBasis LowOddIndex where
  left p := .curv [] p.1.1.1 p.1.1.2
  right p := .gluino [] p.2
  halfWeight := 7
  sameWeight := fun _ => rfl

def basisRaw {ι : Type*} [Fintype ι] (P : MinPairBasis ι) (c : ι → ℂ) : Raw :=
  ∑ p, c p • colorDotRaw (P.left p) (P.right p)

theorem basisRaw_dim {ι : Type*} [Fintype ι] (P : MinPairBasis ι) (c : ι → ℂ) :
    basisRaw P c ∈ polyDim P.halfWeight := by
  unfold basisRaw
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _
    (colorDotRaw_dim_of_sum _ _ _ (P.sameWeight p).le)

/-- Ordered inverse matrices in the actual reading coordinates.
M_inv s is the actual inverse of Columns(6), restricted to its
minimal parity block, not an independently diagonalized matrix. -/
def orderedInverse {ι : Type*} (M_inv : ℕ → Module.End ℂ (ι → ℂ))
    (q : ℕ) : ℕ → Module.End ℂ (ι → ℂ)
  | 0 => LinearMap.id
  | d+1 => (M_inv (q+d)).comp (orderedInverse M_inv q d)

/-- Columns(7) in the constant-ratio branch: exact no averaging
matrix factor beyond (a_T/a_q)^4, ordered inverses retained. -/
def qReading {ι : Type*} (M_inv : ℕ → Module.End ℂ (ι → ℂ))
    (q d : ℕ) (aT aq : ℝ) (v : ι → ℂ) : ι → ℂ :=
  ((aT/aq:ℝ):ℂ)^4 • orderedInverse M_inv q d v

/-- E is the fixed actual bare reading isomorphism on this basis
(Fields(3)–(5)). For a choice of basis by the readings E is the
identity; the source must use the literal normalization, not a
state Gram fit. This is bare Raw, without contact scalar. -/
def qRefRaw {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (M_inv : ℕ → Module.End ℂ (ι → ℂ)) (q d : ℕ)
    (aT aq t h : ℝ) (nF nX : ℕ) (v : ι → ℂ) : Raw :=
  ((aT^((P.halfWeight:ℝ)/2-4):ℝ):ℂ) •
    basisRaw P (fun p => (((t^nF*h^nX)⁻¹:ℝ):ℂ) *
      E.symm (qReading M_inv q d aT aq v) p)

theorem qRefRaw_dim {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (M_inv : ℕ → Module.End ℂ (ι → ℂ)) (q d : ℕ)
    (aT aq t h : ℝ) (nF nX : ℕ) (v : ι → ℂ) :
    qRefRaw P E M_inv q d aT aq t h nF nX v ∈ polyDim P.halfWeight :=
  Submodule.smul_mem _ _ (basisRaw_dim _ _)

/-- Literal terminal site read equals the original D_T L_{T,q} row.
No factor a_q^4 is inserted: Short O^[q] has q-array D_q, unlike
the physical reference Products(3). -/
theorem qRefRaw_at_site {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (M_inv : ℕ → Module.End ℂ (ι → ℂ)) (q d : ℕ)
    (aT aq t h : ℝ) (nF nX : ℕ) (v : ι → ℂ)
    {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (haT : 0 < aT) :
    (aT:ℂ)^4 • polyAt aT U x (qRefRaw P E M_inv q d aT aq t h nF nX v) =
      ∑ p, ((((t^nF*h^nX)⁻¹:ℝ):ℂ) *
        E.symm (qReading M_inv q d aT aq v) p) •
        (∑ c : Fin 3, factorAt U x (P.left p,c) * factorAt U x (P.right p,c)) := by
  unfold qRefRaw basisRaw
  rw [Finset.smul_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  let c : ℂ := (((t^nF*h^nX)⁻¹:ℝ):ℂ) * E.symm (qReading M_inv q d aT aq v) p
  let s : ℂ := ((aT^((P.halfWeight:ℝ)/2-4):ℝ):ℂ)
  have hw : ((P.left p).weight:ℝ) / 2 + ((P.right p).weight:ℝ) / 2 = (P.halfWeight:ℝ)/2 := by
    have h : ((P.left p).weight:ℝ) + ((P.right p).weight:ℝ)=P.halfWeight := by
      exact_mod_cast P.sameWeight p
    linarith
  change (aT:ℂ)^4 • polyAt aT U x (s • (c • colorDotRaw (P.left p) (P.right p))) = _
  rw [smul_comm s c,map_smul,smul_comm ((aT:ℂ)^4) c]
  exact congrArg (fun z : Obs n => c • z) (pair_units_at_site aT haT U x _ _ _ hw)

end ChargeCalibration

#print axioms ChargeCalibration.oldPairContact_B1
#print axioms ChargeCalibration.oldPairContact_B2
#print axioms ChargeCalibration.mean_subtract_contact
#print axioms ChargeCalibration.qRefRaw_dim
#print axioms ChargeCalibration.qRefRaw_at_site

namespace ChargeCalibration
open scoped BigOperators

/-- Literal chronological composition, later inverses on the LEFT. -/
theorem orderedInverse_split {ι : Type*} (M_inv : ℕ → Module.End ℂ (ι → ℂ))
    (q d e : ℕ) :
    orderedInverse M_inv q (d+e) =
      (orderedInverse M_inv (q+d) e).comp (orderedInverse M_inv q d) := by
  induction e with
  | zero => simp [orderedInverse]
  | succ e ih =>
    simp only [Nat.add_succ,orderedInverse,ih,Nat.add_assoc,LinearMap.comp_assoc]

theorem qReading_comp {ι : Type*} (M_inv : ℕ → Module.End ℂ (ι → ℂ))
    (q d e : ℕ) (aT ar aq : ℝ) (har : 0 < ar) (haq : 0 < aq)
    (v : ι → ℂ) :
    qReading M_inv q (d+e) aT aq v =
      qReading M_inv (q+d) e aT ar (qReading M_inv q d ar aq v) := by
  simp only [qReading,orderedInverse_split,LinearMap.comp_apply,map_smul,smul_smul]
  have h : ((aT/aq:ℝ):ℂ)^4 = ((aT/ar:ℝ):ℂ)^4 * ((ar/aq:ℝ):ℂ)^4 := by
    push_cast
    field_simp [har.ne',haq.ne'] <;> ring
  rw [h]

/-- The actual inverse columns are invertible maps on the minimal
parity block; this is the same chronological product as above. -/
def orderedInverseEquiv {ι : Type*} (M_inv : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (q : ℕ) : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)
  | 0 => LinearEquiv.refl ℂ (ι → ℂ)
  | d+1 => (orderedInverseEquiv M_inv q d).trans (M_inv (q+d))

theorem orderedInverse_equiv_apply {ι : Type*}
    (M_inv : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (q d : ℕ) (v : ι → ℂ) :
    orderedInverse (fun s => (M_inv s).toLinearMap) q d v =
      orderedInverseEquiv M_inv q d v := by
  induction d with
  | zero => rfl
  | succ d ih => simp [orderedInverse,orderedInverseEquiv,ih]

/-- The fixed physical Products reference r has a_r^4; Short O^[q]
has no a_q^4. Choosing the fixed-reference vector by the *actual*
inverse column compensates exactly that difference. -/
def fixedReferenceVector {ι : Type*}
    (M_inv : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (r d : ℕ) (aq : ℝ) (u : ι → ℂ) :
    ι → ℂ := (orderedInverseEquiv M_inv r d).symm (((aq:ℂ)^4)⁻¹ • u)

theorem fixedReference_read {ι : Type*}
    (M_inv : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (r d : ℕ) (ar aq : ℝ) (har : 0 < ar) (haq : 0 < aq) (u : ι → ℂ) :
    (ar:ℂ)^4 • qReading (fun s => (M_inv s).toLinearMap) r d aq ar
      (fixedReferenceVector M_inv r d aq u) = u := by
  simp only [qReading,orderedInverse_equiv_apply,fixedReferenceVector,
    LinearEquiv.apply_symm_apply,smul_smul]
  have h : (ar:ℂ)^4 * (((aq/ar:ℝ):ℂ)^4 * ((aq:ℂ)^4)⁻¹) = 1 := by
    push_cast
    field_simp [har.ne',haq.ne'] <;> ring
  rw [h,one_smul]

theorem qReading_smul {ι : Type*} (M_inv : ℕ → Module.End ℂ (ι → ℂ))
    (q d : ℕ) (aT aq : ℝ) (c : ℂ) (u : ι → ℂ) :
    qReading M_inv q d aT aq (c • u) = c • qReading M_inv q d aT aq u := by
  unfold qReading
  rw [map_smul,smul_comm]

theorem fixedReference_terminal_read {ι : Type*}
    (M_inv : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (r d e : ℕ) (aT aq ar : ℝ) (har : 0 < ar) (haq : 0 < aq) (u : ι → ℂ) :
    (ar:ℂ)^4 • qReading (fun s => (M_inv s).toLinearMap) r (d+e) aT ar
      (fixedReferenceVector M_inv r d aq u) =
      qReading (fun s => (M_inv s).toLinearMap) (r+d) e aT aq u := by
  rw [qReading_comp _ r d e aT aq ar haq har]
  rw [← qReading_smul _ (r+d) e aT aq ((ar:ℂ)^4)]
  rw [fixedReference_read M_inv r d ar aq har haq u]

end ChargeCalibration

#print axioms ChargeCalibration.qReading_comp
#print axioms ChargeCalibration.fixedReference_read
#print axioms ChargeCalibration.fixedReference_terminal_read

namespace ChargeCalibration
open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01

/-- Bare row conversion is one linear map, shared by every normalized
source at that cutoff. -/
def bareReadRaw {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (aT t h : ℝ) (nF nX : ℕ) :
    (ι → ℂ) →ₗ[ℂ] Raw where
  toFun := fun v => ((aT^((P.halfWeight:ℝ)/2-4):ℝ):ℂ) •
    basisRaw P (fun p => (((t^nF*h^nX)⁻¹:ℝ):ℂ) * E.symm v p)
  map_add' := by
    intro x y
    unfold basisRaw
    simp only [map_add,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' := by
    intro c x
    unfold basisRaw
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    ring

theorem qRefRaw_bareRead {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (M_inv : ℕ → Module.End ℂ (ι → ℂ))
    (q d : ℕ) (aT aq t h : ℝ) (nF nX : ℕ) (v : ι → ℂ) :
    qRefRaw P E M_inv q d aT aq t h nF nX v =
      bareReadRaw P E aT t h nF nX (qReading M_inv q d aT aq v) := rfl

theorem fixedReference_raw {ι : Type*} [Fintype ι] (P : MinPairBasis ι)
    (E : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (M_inv : ℕ → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (r d e : ℕ) (aT aq ar t h : ℝ) (nF nX : ℕ)
    (har : 0 < ar) (haq : 0 < aq) (u : ι → ℂ) :
    (ar:ℂ)^4 • qRefRaw P E (fun s => (M_inv s).toLinearMap) r (d+e)
      aT ar t h nF nX (fixedReferenceVector M_inv r d aq u) =
    qRefRaw P E (fun s => (M_inv s).toLinearMap) (r+d) e aT aq t h nF nX u := by
  simp only [qRefRaw_bareRead]
  rw [← map_smul,fixedReference_terminal_read M_inv r d e aT aq ar har haq u]

/-- Actual typed derivative-free smear, exactly the summation over
physical sites. The q-reference prefactor is already in the raw
polynomial; no further a_q scaling enters here. -/
def rawSmear (tr : Trajectory) (i N : ℕ) (Q : Raw) (f : Test)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  ∑ x, (tr.a N ^ 4 : ℂ) • (f (tr.pos i N x) • polyAt (tr.a N) U x Q)

theorem rawSmear_of_ren_single {tr : Trajectory} (R : Renormalization tr)
    (i N : ℕ) (V : Label) (Q : Raw)
    (hr : R.ren i N V = Finsupp.single [] Q) (f : Test)
    (U : Config (tr.size i N)) :
    R.smear i N V f U = rawSmear tr i N Q f U := by
  unfold Renormalization.smear rawSmear
  rw [hr]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finsupp.sum_single_index]
  · rfl
  · simp

end ChargeCalibration

#print axioms ChargeCalibration.fixedReference_raw
#print axioms ChargeCalibration.rawSmear_of_ren_single

namespace ChargeCalibration
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 Filter Topology GoT Set
open scoped BigOperators

def B1Index : LowEvenIndex := ⟨(0,1),by decide⟩
def B2Index : LowEvenIndex := ⟨(2,3),by decide⟩

def evenCoord (p : LowEvenIndex) : LowEvenIndex → ℂ :=
  fun j => if j=p then 1 else 0

def oddCoord (k : CurrentKind) (μ α : Fin 4) : LowOddIndex → ℂ :=
  fun p => match k with
    | .S => currentSCoeff μ α p.1 p.2
    | .T => currentTCoeff μ α p.1 p.2

/-- Exact canonical raw basis conversion, not a classical relation
asserted in Raw. B1 and B2 and the increasing-plane currents are
these very finite coefficient vectors. -/
theorem evenCoord_read (p : LowEvenIndex) :
    basisRaw oldEvenBasis (evenCoord p) = rawB p.1.1 p.1.2 := by
  classical
  unfold basisRaw evenCoord
  rw [Finset.sum_eq_single p]
  · simp [oldEvenBasis,rawB]
  · intro b _ hb
    simp [hb]
  · simp

theorem oddCoord_read (k : CurrentKind) (μ α : Fin 4) :
    basisRaw oldOddBasis (oddCoord k μ α) = rawCurrent k μ α := by
  cases k <;>
    simp [basisRaw,oddCoord,oldOddBasis,rawCurrent,rawS,rawT,LowOddIndex,Fintype.sum_prod_type]

/-- The two actual bare reading maps and chronological inverse
columns at the same fixed cutoff. No independently chosen field
normalization is introduced for any row of the panel. -/
structure ActualMinColumns where
  E6 : (LowEvenIndex → ℂ) ≃ₗ[ℂ] (LowEvenIndex → ℂ)
  E7 : (LowOddIndex → ℂ) ≃ₗ[ℂ] (LowOddIndex → ℂ)
  inverse6 : ℕ → (LowEvenIndex → ℂ) ≃ₗ[ℂ] (LowEvenIndex → ℂ)
  inverse7 : ℕ → (LowOddIndex → ℂ) ≃ₗ[ℂ] (LowOddIndex → ℂ)

/-- Literal bare raw polynomial for each canonical calibration tag.
Actual physical reading v is E applied to its fixed canonical
coefficient vector. All current and bilinear rows use same columns. -/
def qRefTag (C : ActualMinColumns) (q d : ℕ) (aT aq t h : ℝ) :
    CalibrationTag → Raw
  | .B1 => qRefRaw oldEvenBasis C.E6 (fun s => (C.inverse6 s).toLinearMap)
      q d aT aq t h 0 2 (C.E6 (evenCoord B1Index))
  | .B2 => qRefRaw oldEvenBasis C.E6 (fun s => (C.inverse6 s).toLinearMap)
      q d aT aq t h 0 2 (C.E6 (evenCoord B2Index))
  | .current k μ α => qRefRaw oldOddBasis C.E7 (fun s => (C.inverse7 s).toLinearMap)
      q d aT aq t h 1 1 (C.E7 (oddCoord k μ α))

theorem qRefTag_dim (C : ActualMinColumns) (q d : ℕ) (aT aq t h : ℝ)
    (tag : CalibrationTag) :
    qRefTag C q d aT aq t h tag ∈ polyDim
      (match tag with | .B1 | .B2 => 6 | .current _ _ _ => 7) := by
  cases tag <;> exact qRefRaw_dim _ _ _ _ _ _ _ _ _ _ _ _

/-- Actual physical q-reference field on the same terminal lattice,
with typed own-mean subtraction. In particular the B1/B2
deterministic contact is canceled, not stored in polyDim. -/
def qRefSlotSmear (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (profiles : CalibrationProfile → Test) (s : CalibrationSlot)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  rawSmear tr i N (qRefTag C q (N-q) (tr.a N) (tr.a q) t h s.tag) (profiles s.profile) U

def qRefSlotField (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (profiles : CalibrationProfile → Test) (s : CalibrationSlot)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  qRefSlotSmear tr i N q C t h profiles s U -
    algebraMap ℂ _ (expect (tr.β i N) (tr.m i N)
      (qRefSlotSmear tr i N q C t h profiles s))

/-- Exact actual lattice expectation of the finite calibration word,
in original field order and with one undivided AP denominator. -/
def qRefWordRead (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (profiles : CalibrationProfile → Test) (w : CalibrationWord) : ℂ :=
  expect (tr.β i N) (tr.m i N) fun U =>
    (w.map (fun s => qRefSlotField tr i N q C t h profiles s U)).prod

/-- Literal compact bump and nested plateau profiles. The derivative
templates are determined from these tests, not independently fitted.
Native profile [μ] performs the exact old-axis μ→time-first μ+1. -/
structure ActualCalibrationProfiles where
  g gp f f1 f2 : Test
  compact : HasCompactSupport g ∧ HasCompactSupport gp ∧
    HasCompactSupport f ∧ HasCompactSupport f1 ∧ HasCompactSupport f2
  inner : ∃ U : Set E4, IsOpen U ∧ tsupport g ⊆ U ∧ ∀ x ∈ U, f2 x = 1
  middle : ∃ U : Set E4, IsOpen U ∧ tsupport f2 ⊆ U ∧ ∀ x ∈ U, f x = 1
  outer : ∃ U : Set E4, IsOpen U ∧ tsupport f ⊆ U ∧ ∀ x ∈ U, f1 x = 1

def ActualCalibrationProfiles.read (P : ActualCalibrationProfiles) (aq : ℝ) :
    CalibrationProfile → Test
  | .g => P.g
  | .gp => P.gp
  | .dg μ => (aq:ℂ) • profile [μ] P.g
  | .df μ => (aq:ℂ) • profile [μ] P.f
  | .df1 μ => (aq:ℂ) • profile [μ] P.f1
  | .df2 μ => (aq:ℂ) • profile [μ] P.f2

theorem restore_stripped_derivative (aq : ℝ) (haq : 0 < aq) (μ : Fin 4) (f : Test) :
    ((aq:ℂ)⁻¹) • ((aq:ℂ) • profile [μ] f) = profile [μ] f := by
  rw [smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr haq.ne'),one_smul]

/-- All five scaled tests come from one base cell roster. This is
fixed before q and before the individual experiment. -/
def ActualCalibrationProfiles.scaledFrom (P B : ActualCalibrationProfiles) (aq : ℝ) : Prop :=
  ∀ x : E4, P.g x = B.g (aq⁻¹ • x) ∧ P.gp x = B.gp (aq⁻¹ • x) ∧
    P.f x = B.f (aq⁻¹ • x) ∧ P.f1 x = B.f1 (aq⁻¹ • x) ∧ P.f2 x = B.f2 (aq⁻¹ • x)

/-- Stripped derivative of the actual dilated test is the dilated
ordinary derivative of the fixed base test. No ad hoc factor of two. -/
theorem stripped_derivative_dilation (aq : ℝ) (haq : 0<aq)
    (base scaled : Test) (hs : ∀ x : E4, scaled x = base (aq⁻¹ • x))
    (μ : Fin 4) (x : E4) :
    ((aq:ℂ) • profile [μ] scaled) x = profile [μ] base (aq⁻¹ • x) := by
  let A : E4 →L[ℝ] E4 := aq⁻¹ • ContinuousLinearMap.id ℝ E4
  have hf : (scaled : E4 → ℂ) = fun y => base (A y) := by
    funext y
    simpa [A] using hs y
  have hd : fderiv ℝ scaled x = (fderiv ℝ base (A x)).comp A := by
    rw [hf]
    exact (base.differentiableAt.hasFDerivAt.comp x A.hasFDerivAt).fderiv
  simp only [profile,List.foldr_cons,List.foldr_nil,SchwartzMap.smul_apply,
    SchwartzMap.pderivCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,A,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Complex.real_smul,smul_eq_mul]
  rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ haq.ne',Complex.ofReal_one,one_mul]

/-- Actual selected word limit is tied to the same trajectory, fixed
q, profile family and common cutoff history. The column/width inputs
are the literal original inverse columns and physical units. -/
structure ActualQRead (tr : Trajectory) (i q : ℕ) (c : ℕ → ℕ)
    (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
    (base : ActualCalibrationProfiles) (profiles : CalibrationProfile → Test) where
  E6 : (LowEvenIndex → ℂ) ≃ₗ[ℂ] (LowEvenIndex → ℂ)
  E7 : (LowOddIndex → ℂ) ≃ₗ[ℂ] (LowOddIndex → ℂ)
  fixedRead6 : ∀ N, (columns N).E6 = E6
  fixedRead7 : ∀ N, (columns N).E7 = E7
  observed : CalibrationWord → ℂ
  profile_source : ∃ P : ActualCalibrationProfiles,
    P.scaledFrom base (tr.a q) ∧ profiles = P.read (tr.a q)
  compact : ∀ p, HasCompactSupport (profiles p)
  separated : ∀ r (p : Fin (readTemplate r).n),
    ((readTemplate r).word p).Pairwise fun s t =>
      Disjoint (tsupport (profiles s.profile)) (tsupport (profiles t.profile))
  limits : ∀ r (p : Fin (readTemplate r).n), Tendsto
    (fun j => qRefWordRead tr i (c j) q (columns (c j)) (t (c j)) (h (c j)) profiles
      ((readTemplate r).word p)) atTop (𝓝 (observed ((readTemplate r).word p)))

/-- A typed four-plus-three calibration panel can now only use the
actual selected word limits if its observed column equals this
literal source. No free or partition reading is refit. -/
theorem actual_q_panel_read {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {base : ActualCalibrationProfiles}
    {profiles : CalibrationProfile → Test}
    (Q : ActualQRead tr i q c columns t h base profiles)
    {p : Frame} {b : Free} {L W C₀ ε : ℝ}
    (A : ActualRawPanel p b L q W C₀ ε) (hsame : A.observed = Q.observed) :
    Panel p (rawReadings Q.observed) b L q W C₀ ε := by
  rw [← hsame]
  exact panel_of_actual_raw A

end ChargeCalibration

#print axioms ChargeCalibration.evenCoord_read
#print axioms ChargeCalibration.oddCoord_read
#print axioms ChargeCalibration.qRefTag_dim
#print axioms ChargeCalibration.actual_q_panel_read
