import OwnerExactPair
import XuGap.ActualFiniteSU2OverlapU01

/-! Actual pointwise change of coordinates from the original all-AP U01
kernel to the owner's actual coarse kernel. No change of gauge law. -/
namespace Step17Source.Occupied.Reindex
noncomputable section
open Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator
open Paper
open Step17Source.Occupied.Exact
-- The notation below keeps the original source namespace distinct from Paper.
namespace Orig
end Orig
open XuGap.ActualSU2HaarU01 (mat)
variable (N : ℕ+)
instance : NeZero N.val := ⟨N.ne_zero⟩

abbrev SourceSite := XuGap.ActualFiniteSU2OverlapU01.Site N.val
abbrev SourceSlot := XuGap.ActualFiniteSU2OverlapU01.Slot N.val
abbrev SourceConfig := XuGap.ActualFiniteSU2OverlapU01.Config N.val

def coordinateEquiv : SourceSite N ≃ (Fin 4 → Fin N.val) where
  toFun := XuGap.ActualFiniteSU2OverlapU01.coord
  invFun := fun f => (f 0, f 1, f 2, f 3)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl

/-- The original seam lies on the last site. Shift every coordinate so that
it is exactly the owner seam, not an AP change in only one direction. -/
def siteEquiv (cut : Lattice N) : SourceSite N ≃ Lattice N :=
  (coordinateEquiv N).trans ((Equiv.piCongrRight fun _ => (ZMod.finEquiv N.val).toEquiv).trans
    (Equiv.addRight (cut + fun _ => 1)))

theorem site_apply (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    siteEquiv N cut x i = ZMod.finEquiv N.val (XuGap.ActualFiniteSU2OverlapU01.coord x i) + cut i + 1 := by
  change ZMod.finEquiv N.val (XuGap.ActualFiniteSU2OverlapU01.coord x i) + (cut i + 1) = _
  abel

def slotEquiv (cut : Lattice N) : SourceSlot N ≃ Component N :=
  Equiv.prodCongr (siteEquiv N cut) (Equiv.refl _)

/-- Exact conversion of a Paper SU(2) link to the original group subtype. -/
def sourceLink (g : Paper.SU2) : XuGap.ActualSU2HaarU01.SU2 :=
  ⟨⟨g.val, (mem_specialUnitaryGroup_iff.mp g.property).1⟩,
    (mem_specialUnitaryGroup_iff.mp g.property).2⟩

@[simp] theorem sourceLink_mat (g : Paper.SU2) : mat (sourceLink g) = g.val := rfl

def sourceConfig (cut : Lattice N) (U : GaugeField N) : SourceConfig N :=
  fun l => sourceLink (U (siteEquiv N cut l.1,l.2))

theorem original_color_basis (a : Fin 3) :
    XuGap.ActualFiniteSU2OverlapU01.colorBasis a = I • Paper.pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [XuGap.ActualFiniteSU2OverlapU01.colorBasis,Paper.pauli,Matrix.smul_apply,smul_eq_mul]

theorem color_equal (g : Paper.SU2) (a b : Fin 3) :
    (XuGap.ActualFiniteSU2OverlapU01.adjColor (sourceLink g) a b : ℂ) = Paper.adjoint g a b := by
  unfold XuGap.ActualFiniteSU2OverlapU01.adjColor XuGap.ActualFiniteSU2OverlapU01.traceReal
    XuGap.ActualFiniteSU2OverlapU01.fundamental
  rw [sourceLink_mat,original_color_basis,original_color_basis]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [← mul_assoc,I_mul_I,neg_one_mul,Complex.neg_re]
  rw [← Complex.conj_eq_iff_re.mp (Paper.adjoint_real g a b)]
  congr 1
  change -(1/2:ℝ)*- _ = ((1/2:ℂ)*trace (Paper.pauli a*(g.val*Paper.pauli b*star g.val))).re
  norm_num [Complex.mul_re,Matrix.mul_assoc]

theorem advance_coord (x : SourceSite N) (i j : Fin 4) :
    XuGap.ActualFiniteSU2OverlapU01.coord (XuGap.ActualFiniteSU2OverlapU01.advance x i) j =
    XuGap.ActualFiniteSU2OverlapU01.coord x j + if j=i then 1 else 0 := by
  rcases x with ⟨a,b,c,d⟩
  fin_cases i <;> fin_cases j <;> simp [XuGap.ActualFiniteSU2OverlapU01.coord,
    XuGap.ActualFiniteSU2OverlapU01.advance]

theorem advance_equal (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    siteEquiv N cut (XuGap.ActualFiniteSU2OverlapU01.advance x i) = siteEquiv N cut x + unitStep i := by
  funext j
  rw [site_apply,Pi.add_apply,advance_coord,map_add,site_apply]
  by_cases e : j=i
  · subst j
    simp [unitStep]
    abel
  · simp [unitStep,e]

theorem finEquiv_cast (n : ℕ) [NeZero n] (f : Fin n) :
    ZMod.finEquiv n f = (f.val : ZMod n) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv n f)]
  congr 1
  cases n with
  | zero => exact Fin.elim0 f
  | succ n => rfl

theorem seam_equal (cut : Lattice N) (x : SourceSite N) (i : Fin 4) :
    XuGap.ActualFiniteSU2OverlapU01.spinSeam x i =
      (if siteEquiv N cut x i = cut i then -1 else 1 : ℂ) := by
  unfold XuGap.ActualFiniteSU2OverlapU01.spinSeam
  congr 1
  apply propext
  rw [site_apply]
  let f := XuGap.ActualFiniteSU2OverlapU01.coord x i
  change f.val+1=N.val ↔ ZMod.finEquiv N.val f + cut i + 1 = cut i
  rw [finEquiv_cast]
  constructor
  · intro h
    have z : (f.val : ZMod N.val) + 1 = 0 := by
      rw [← Nat.cast_one,← Nat.cast_add,h,ZMod.natCast_self]
    calc
      _ = ((f.val : ZMod N.val) + 1) + cut i := by abel
      _ = _ := by simp [z]
  · intro h
    have z : (f.val : ZMod N.val) + 1 = 0 := by
      apply add_right_cancel (b:=cut i)
      calc
        _ = (f.val : ZMod N.val) + cut i + 1 := by abel
        _ = _ := by simpa using h
    rw [← Nat.cast_one,← Nat.cast_add] at z
    have z' := congrArg ZMod.val z
    rw [ZMod.val_natCast,ZMod.val_zero] at z'
    have hle : f.val+1 ≤ N.val := f.isLt
    by_contra hn
    rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hle hn)] at z'
    omega

def reindexOp (cut : Lattice N) :
    XuGap.ActualFiniteSU2OverlapU01.Op N.val ≃ₐ[ℂ] FieldOp N :=
  Matrix.reindexAlgEquiv ℂ ℂ (slotEquiv N cut)

@[simp] theorem reindex_entry (cut : Lattice N)
    (A : XuGap.ActualFiniteSU2OverlapU01.Op N.val) (p q : SourceSlot N) :
    reindexOp N cut A (slotEquiv N cut p) (slotEquiv N cut q) = A p q := by
  simp [reindexOp,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply]

@[simp] theorem slot_apply (cut : Lattice N) (p : SourceSlot N) :
    slotEquiv N cut p = (siteEquiv N cut p.1,p.2) := rfl

theorem reindex_ext (cut : Lattice N) {A B : FieldOp N}
    (h : ∀ p q : SourceSlot N, A (slotEquiv N cut p) (slotEquiv N cut q) =
      B (slotEquiv N cut p) (slotEquiv N cut q)) : A = B := by
  ext p q
  obtain ⟨p,rfl⟩ := (slotEquiv N cut).surjective p
  obtain ⟨q,rfl⟩ := (slotEquiv N cut).surjective q
  exact h p q

theorem spin_equal (cut : Lattice N) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.liftSpin A) = Paper.onSpin A := by
  apply reindex_ext N cut
  intro p q
  rw [reindex_entry,slot_apply,slot_apply]
  simp only [XuGap.ActualFiniteSU2OverlapU01.liftSpin,Paper.onSpin,Matrix.of_apply,
    (siteEquiv N cut).injective.eq_iff,Matrix.one_apply]
  split_ifs <;> simp_all

theorem shift_equal (cut : Lattice N) (U : GaugeField N) (i : Fin 4) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.shift (sourceConfig N cut U) i) =
      Paper.hopping cut U i := by
  apply reindex_ext N cut
  intro p q
  rw [reindex_entry,slot_apply,slot_apply]
  simp only [XuGap.ActualFiniteSU2OverlapU01.shift,Paper.hopping,Matrix.of_apply]
  simp only [← advance_equal N cut, (siteEquiv N cut).injective.eq_iff]
  rw [seam_equal N cut]
  simp only [sourceConfig,color_equal, Matrix.one_apply]
  by_cases h : q.1 = XuGap.ActualFiniteSU2OverlapU01.advance p.1 i
  · have h' := h.symm
    by_cases v : p.2.1=q.2.1
    · rw [if_pos ⟨h,v⟩,if_pos h',if_pos v,one_mul]
    · rw [if_neg (fun a => v a.2),if_pos h',if_neg v,zero_mul,mul_zero]
  · have h' := Ne.symm h
    rw [if_neg (fun a => h a.1),if_neg h']

theorem reindex_star (cut : Lattice N) (A : XuGap.ActualFiniteSU2OverlapU01.Op N.val) :
    reindexOp N cut (star A) = star (reindexOp N cut A) := by
  apply reindex_ext N cut
  intro p q
  rw [Matrix.star_apply,reindex_entry,Matrix.star_apply,reindex_entry]

theorem reindex_real_smul (cut : Lattice N) (r : ℝ)
    (A : XuGap.ActualFiniteSU2OverlapU01.Op N.val) :
    reindexOp N cut ((r:ℂ) • A) = r • reindexOp N cut A := by
  rw [map_smul]
  rfl

theorem wilson_equal (cut : Lattice N) (U : GaugeField N) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.wilsonX (sourceConfig N cut U)) =
      Paper.wilson cut U := by
  unfold XuGap.ActualFiniteSU2OverlapU01.wilsonX XuGap.ActualFiniteSU2OverlapU01.wilsonLap
    XuGap.ActualFiniteSU2OverlapU01.wilsonDiff Paper.wilson
  simp_rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
  simp only [map_add,map_neg,map_one,map_sum,map_mul,map_sub,reindex_real_smul,
    reindex_star,shift_equal,spin_equal]
  rfl

theorem hermitian_equal (cut : Lattice N) (U : GaugeField N) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.wilsonH (sourceConfig N cut U)) =
      Paper.hermitianWilson cut U := by
  unfold XuGap.ActualFiniteSU2OverlapU01.wilsonH Paper.hermitianWilson XuGap.ActualFiniteSU2OverlapU01.chir
  rw [map_mul,spin_equal,wilson_equal]
  rfl

theorem coeff_equal (k : ℕ) : XuGap.ActualFiniteSU2OverlapU01.signCoeff k = YM.CF.SignScalar.c k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [XuGap.ActualFiniteSU2OverlapU01.signCoeff,YM.CF.SignScalar.c,ih]

theorem slack_equal (cut : Lattice N) (A : XuGap.ActualFiniteSU2OverlapU01.Op N.val) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.slack A) =
      YM.CF.slack (reindexOp N cut A) := by
  unfold XuGap.ActualFiniteSU2OverlapU01.slack YM.CF.slack
  rw [map_sub,map_one]
  change _ = 1 - (1/256:ℝ) • (reindexOp N cut A)^2
  rw [← map_pow]
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    congrArg (fun M : FieldOp N => 1 - M) (reindex_real_smul N cut (1/256) (A^2))

theorem polarity_equal (cut : Lattice N) (A : XuGap.ActualFiniteSU2OverlapU01.Op N.val) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.polarity A) =
      YM.CF.polarity (reindexOp N cut A) := by
  let E := (reindexOp N cut).toLinearEquiv.toContinuousLinearEquiv
  have t (f : ℕ → XuGap.ActualFiniteSU2OverlapU01.Op N.val) :
      reindexOp N cut (∑' k, f k) = ∑' k, reindexOp N cut (f k) :=
    E.map_tsum
  unfold XuGap.ActualFiniteSU2OverlapU01.polarity YM.CF.polarity YM.CF.rsEval YM.CF.rsTerm
  rw [map_mul,t]
  congr 1
  · simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      reindex_real_smul N cut (1/16) A
  · congr 1
    funext k
    rw [reindex_real_smul,map_pow,slack_equal,coeff_equal]

/-- Series equals the owner's CFC only on the actual regular Wilson band. -/
theorem overlap_equal (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.overlap (sourceConfig N cut U)) =
      Paper.overlap cut U := by
  unfold XuGap.ActualFiniteSU2OverlapU01.overlap Paper.overlap XuGap.ActualFiniteSU2OverlapU01.chir
  have band := YM.CF.Lat.band Paper.adjointHom U cut (Paper.plaq_regular U h)
  rw [Paper.hermitian_is] at band
  change _ = (1/2:ℝ) • _
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,reindex_real_smul,map_add,map_one,map_mul,
    spin_equal,polarity_equal,hermitian_equal,Paper.polarity_is band]
  rfl

theorem charge_equal (cut : Lattice N) :
    reindexOp N cut (XuGap.ActualFiniteSU2OverlapU01.charge (n:=N.val)) =
      Paper.onSpin Step17Source.Bilinear.originalCharge := by
  unfold XuGap.ActualFiniteSU2OverlapU01.charge
  rw [spin_equal]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [XuGap.ActualFiniteSU2OverlapU01.chargeSpin,
      XuGap.ActualFiniteSU2OverlapU01.spinJ,XuGap.ActualFiniteSU2OverlapU01.gradingSpin,
      Step17Source.Bilinear.originalCharge,Matrix.mul_apply,Fin.sum_univ_succ]

def targetCut : Lattice N := fun _ => ((N.val/2:ℕ):ZMod N.val)

def linkedConfig (U : GaugeField (N*2)) : SourceConfig N :=
  sourceConfig N (targetCut N) (Paper.fermionLinks U)

/-- The original U01 occupied projection on these same coarse links is the
owner donor's projector, not a fitted auxiliary field or reselected gauge
configuration. This series reindex is exact before using the gap. -/
theorem projector_equal (U : GaugeField (N*2)) :
    reindexOp N (targetCut N) ((1/2:ℂ) • (1 +
      XuGap.ActualFiniteSU2OverlapU01.polarity
        (XuGap.ActualFiniteSU2OverlapU01.wilsonH (linkedConfig N U)))) =
      YM.CF.projector (Paper.hermitianWilson (targetCut N) (Paper.fermionLinks U)) := by
  unfold linkedConfig YM.CF.projector
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,reindex_real_smul,map_add,map_one,
    polarity_equal,hermitian_equal]

/-- Exact literal original-basis Majorana kernel of the Target on every
regular linked gauge fiber. This does not require invertibility of D. -/
theorem linked_kernel_equal (U : GaugeField (N*2)) (h : Regular (Paper.fermionLinks U)) :
    reindexOp N (targetCut N) (XuGap.ActualFiniteSU2OverlapU01.majoranaMatrix
      (linkedConfig N U) XuGap.ActualFiniteSU2OverlapU01.masslessTuning) =
        Step17Source.Bilinear.originalKernel U := by
  rw [XuGap.ActualFiniteSU2OverlapU01.majoranaMatrix,
    XuGap.ActualFiniteSU2OverlapU01.massive_zero,map_mul,charge_equal]
  unfold linkedConfig Step17Source.Bilinear.originalKernel
  rw [overlap_equal N _ _ h]
  rfl

/-- The exact physical Wilson density supplies the regular band for the
linked kernel. It is not identified with the older one-lattice U01 density. -/
theorem weighted_kernel_equal (β : ℝ) {c : Paper.SU2 → ℝ} (hc : IsCutoff c)
    (U : GaugeField (N*2)) (h : Paper.wilsonWeight β c U ≠ 0) :
    reindexOp N (targetCut N) (XuGap.ActualFiniteSU2OverlapU01.majoranaMatrix
      (linkedConfig N U) XuGap.ActualFiniteSU2OverlapU01.masslessTuning) =
        Step17Source.Bilinear.originalKernel U :=
  linked_kernel_equal N U ((Paper.wilsonFamily N β hc).regular U h)

end
end Step17Source.Occupied.Reindex

#print axioms Step17Source.Occupied.Reindex.sourceLink_mat
#print axioms Step17Source.Occupied.Reindex.original_color_basis
#print axioms Step17Source.Occupied.Reindex.color_equal
#print axioms Step17Source.Occupied.Reindex.site_apply
#print axioms Step17Source.Occupied.Reindex.advance_equal
#print axioms Step17Source.Occupied.Reindex.seam_equal
#print axioms Step17Source.Occupied.Reindex.reindex_entry
#print axioms Step17Source.Occupied.Reindex.spin_equal
#print axioms Step17Source.Occupied.Reindex.shift_equal
#print axioms Step17Source.Occupied.Reindex.reindex_star
#print axioms Step17Source.Occupied.Reindex.reindex_real_smul
#print axioms Step17Source.Occupied.Reindex.wilson_equal
#print axioms Step17Source.Occupied.Reindex.hermitian_equal
#print axioms Step17Source.Occupied.Reindex.coeff_equal
#print axioms Step17Source.Occupied.Reindex.slack_equal
#print axioms Step17Source.Occupied.Reindex.polarity_equal
#print axioms Step17Source.Occupied.Reindex.overlap_equal
#print axioms Step17Source.Occupied.Reindex.charge_equal
#print axioms Step17Source.Occupied.Reindex.projector_equal
#print axioms Step17Source.Occupied.Reindex.linked_kernel_equal
#print axioms Step17Source.Occupied.Reindex.weighted_kernel_equal
