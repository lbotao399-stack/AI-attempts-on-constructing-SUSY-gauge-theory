import SectorGap.E4

/-!
# The literal E4 point read on the star of the measured field

The chiral slot in the Ward convention is the star of the plus field.
At a real reading both have the same coefficient. The star field itself
is used in both the point reading and the compact-smear identity.
-/

noncomputable section
open GoT GoT.Ward XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Continuum
open CompactChart

variable {T : Theory} (A : Continuum T) (h : SYM T)
    {V : T.L} {u q : ℂ}

def tag (T : Theory) (V : T.L) : Bool × Lab T :=
  (false,lab T (T.star V) 0)

def reading (V : T.L) : ℂ :=
  (A.M.Z.fields.form (tag T V)).read 0 A.M.Z.fields.vacuum A.M.Z.fields.vacuum

theorem tag_label (e : T.star V = q • T.φb) :
    (chart A.M h).label false (q • A.M.s) = tag T V := by
  change A.M.C.label false (q • lab T T.φb 0) = (false,lab T (T.star V) 0)
  rw [A.M.label,WardLib.ModelCharges.lab_smul,mul_zero,e]

include h in
theorem point_star (e : T.star V = q • T.φb) (g : q * (chart A.M h).mean A.M.s = u) :
    PointSignal A (T.star V) u := by
  obtain ⟨vev,read,_⟩ := Proof.VacuumValue Proof.RealFormDense T h
  have pt : (chart A.M h).mean A.M.s = vev T.φb :=
    WardLib.ModelPoint.mean_s A.M (v := vev T.φb) (read T.φb)
  rw [pt] at g
  have pe : T.par T.φb = T.φb := (h.φ_scalar _).2
  have ev : T.par (T.star V) = T.star V := by rw [e,map_smul,pe]
  have half : part T false (T.star V) = T.star V := by simp [part,ev]; module
  have lo : WardLib.ModelCharges.low A.M A.M.Z.fields.vacuum = T.Ω :=
    Subtype.ext A.M.vacuum
  intro x
  refine congrFun (WardLib.ModelPinned.read_unique (g := fun _ => u)
    ((A.M.Z.fields.form (false,lab T (T.star V) 0)).continuous _ _) continuous_const ?_) x
  intro f hf
  rw [WardLib.ModelPoint.read_int A.M false (T.star V) 0 f hf,lo,A.M.vacuum,
    WardLib.ModelCharges.ext_apply,half,MeasureTheory.integral_mul_const]
  simp only [ite_self,zero_mul,zero_smul,add_zero]
  rw [e,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    Submodule.coe_smul,inner_smul_right,read T.φb f,← mul_assoc,g,mul_comm]

/-- At every compact real test, equality as maps on the actual common
smooth domain. In particular the field used by the FZ equation has no
additional vacuum term. -/
theorem chiral (hq : q ≠ 0) (e : T.star V = q • T.φb) (f : TestSupport.Compact) :
    (A.M.Z.fields.smear (tag T V) f.val.val).act =
      ((Units.multiplet hq (fields A.M h)).fz f).scalar := by
  have pe : T.par T.φb = T.φb := (h.φ_scalar _).2
  have ev : T.par (T.star V) = T.star V := by rw [e,map_smul,pe]
  have half : part T false (T.star V) = T.star V := by simp [part,ev]; module
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ((A.M.Z.fields.smear (false,lab T (T.star V) 0) f.val.val).act v : T.H) =
    ((q • (A.M.F.fz f.val).scalar) v : T.H)
  rw [WardLib.ModelPinned.smear_pinned A.M false (T.star V) 0 f.val.val f.property
      v (WardLib.ModelCharges.low A.M v) rfl,
    WardLib.ModelCharges.ext_apply,half,LinearMap.smul_apply,Submodule.coe_smul,
    A.M.scalar f.val v (WardLib.ModelCharges.low A.M v) rfl]
  simp only [ite_self,zero_mul,zero_smul,add_zero,e,map_smul,LinearMap.smul_apply,Submodule.coe_smul]

include h in
theorem star_name (V : T.L) :
    A.M.Z.fields.conjugate (false,lab T V 0) = tag T V := by
  simp only [A.conjugate h,WardProof.FieldsModel.st_lab,map_zero,tag]

theorem smear_slot (V : T.L) (f : TestSupport.Compact) :
    (A.M.Z.fields.smear (false,lab T V 0) f.val.val).act =
      (fields A.M h).smear f false (lab T V 0) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact (WardLib.ModelPinned.smear_pinned A.M false V 0 f.val.val f.property x
    (WardLib.ModelCharges.low A.M x) rfl).trans
      (A.M.smear f.val false V 0 x (WardLib.ModelCharges.low A.M x) rfl).symm

/-- The plus label is in the conjugate FZ slot in the interchanged spin
convention. This retains the field and not only its vacuum value. -/
theorem plus (hq : q ≠ 0) (e : T.star V = q • T.φb) (f : TestSupport.Compact) :
    (A.M.Z.fields.smear (false,lab T V 0) f.val.val).act =
      ((Units.multiplet hq (fields A.M h)).fz f).scalarStar := by
  have a := paired A.M h (lab T (T.star V) 0) f false
  rw [WardProof.FieldsModel.st_lab,(Proof.AdjointAlgebra Proof.RealFormDense T h).1 V,map_zero] at a
  have first := A.chiral h hq e f
  rw [tag,A.smear_slot h] at first
  rw [first] at a
  rw [A.smear_slot h]
  exact a.unique ((Units.multiplet hq (fields A.M h)).fz f).adjoint

def scaled_packet (hq : q ≠ 0) :
    NativeE4SourcePacket (Units.chart hq (chart A.M h)) (A.stressIndex h) where
  E1 := {
    dagger := (A.packet h).E1.dagger
    law := ⟨(A.packet h).E1.law.adj,(A.packet h).E1.law.derivative⟩
    test := (A.packet h).E1.test
    real := (A.packet h).E1.real }
  ward := (A.packet h).ward

theorem scaled_normalization (hq : q ≠ 0) :
    ActualNormalizedChart (Units.chart hq (chart A.M h)) 2 (A.scaled_packet h hq).E1.dagger :=
  actualNormalizedChart_of_stress (Units.chart hq (chart A.M h)) (by norm_num : (2:ℝ) ≠ 0)
    (real_tests A.M h) (all_tests A.M h) (names A.M h)
    (parity A.M h A.Fr).label (A.scaled_packet h hq).E1.law
    ⟨(A.stress h).even,(A.stress h).div,(A.stress h).charge⟩

end SectorGap.Continuum

#print axioms SectorGap.Continuum.tag_label
#print axioms SectorGap.Continuum.point_star
#print axioms SectorGap.Continuum.chiral
#print axioms SectorGap.Continuum.star_name
#print axioms SectorGap.Continuum.smear_slot
#print axioms SectorGap.Continuum.plus
#print axioms SectorGap.Continuum.scaled_packet
#print axioms SectorGap.Continuum.scaled_normalization
