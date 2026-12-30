import SectorGap.TestSupport
import WardProof.FrameExists
import WardProof.FieldsModel
import GoT.Proof.PointField
import GoT.Proof.LowEnergy
import GoT.Proof.EnergyDense
import GoT.Proof.TransferSupport
import GoT.Proof.SymbolBound
import GoT.Proof.AdjointAlgebra
import GoT.Proof.RealFormDense
import D4Bridge.ChartOrigin
import D4Bridge.CurrentDomain

/-!
# Repairing the real-test index on the GoT sector

The direct continuum theorem requires surjectivity from compact real
tests. We prove both the obstruction for the original index and the
repair. Even the identity summand of the label quotient is kept.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory GoT GoT.Ward XuGap.NativeSchwartz
open GoT.WardLib.ModelCharges GoT.WardLib.ModelPinned
open GoT.WardLib.MultipletMaps GoT.WardProof.FieldsModel

namespace SectorGap.CompactChart
open TestSupport

variable {T : Theory} (M : Model T) (h : SYM T)

theorem original_not_all : ¬ M.C.allTests := not_onto M.test

theorem point : Stmt.PointField :=
  Proof.PointField (Proof.LowEnergy Proof.SymbolBound) (Proof.EnergyDense Proof.SymbolBound)
    (Proof.TransferSupport (Proof.LowEnergy Proof.SymbolBound))

/-- A constant term in the extended label is allowed. Identify the
matrix coefficient of the nonconstant summand from compact tests. -/
theorem extended_zero (sy : SYM T) (V : T.L) (z : ℂ) (v : T.U.smooth)
    (hz : ∀ f : Test, HasCompactSupport ⇑f → ext T (V,z) f v = 0) (g : Test) :
    ext T (V,z) g v = 0 := by
  obtain ⟨_, _, Φ, _, read⟩ := point T sy V
  have eq (u : T.U.smooth) (k : Test) :
      ⟪(u : T.H), (ext T (V,z) k v : T.H)⟫_ℂ =
        (∫ x, k x * Φ (T.U.move (-x) u) (T.U.move (-x) v)) -
        ∫ x, k x * (-z * ⟪(u : T.H), (v : T.H)⟫_ℂ) := by
    rw [ext_apply, Submodule.coe_add, inner_add_right, Submodule.coe_smul,
      inner_smul_right, (read u v).2, integral_mul_const]
    ring
  have van (u : T.U.smooth) : ⟪(u : T.H), (ext T (V,z) g v : T.H)⟫_ℂ = 0 := by
    have e := read_unique (read u v).1
      (g := fun _ => -z * ⟪(u : T.H), (v : T.H)⟫_ℂ) continuous_const
      fun f hf => sub_eq_zero.mp (by rw [← eq, hz f hf, Submodule.coe_zero, inner_zero_right])
    rw [eq]
    exact sub_eq_zero.mpr (integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (fun b => g x * b) (congrFun e x)))
  exact Subtype.ext (inner_self_eq_zero.mp (van _))

include h in
theorem detection : slotDetection M.C := by
  intro p a ha t
  obtain ⟨⟨V,z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine LinearMap.ext fun v => Subtype.ext ?_
  change (M.F.smear t p (lab T V z) v : T.H) = 0
  rw [M.smear t p V z v (low M v) rfl]
  refine congrArg (fun x : T.U.smooth => (x : T.H))
    (extended_zero h (part T p V) (if p then 0 else z) (low M v) ?_ t.val)
  intro f hf
  refine Subtype.ext ?_
  rw [← smear_pinned M p V z f hf v (low M v) rfl, ← M.label, ← M.C.sample f hf]
  have a0 := ha f hf
  change M.F.smear (M.C.test f).1 p (lab T V z) +
    Complex.I • M.F.smear (M.C.test f).2 p (lab T V z) = 0 at a0
  rw [a0]
  rfl

include h in
theorem separates {v w : Lab T}
    (e : ∀ (i : Compact) p, M.F.smear i.val p v = M.F.smear i.val p w) : v = w := by
  apply M.F.detects
  intro f p
  rw [← sub_eq_zero, ← map_sub]
  apply detection M h p (v - w) _ f
  intro k hk
  have d := compact_parts M.test k hk
  change M.F.smear (M.C.test k).1 p (v - w) +
    Complex.I • M.F.smear (M.C.test k).2 p (v - w) = 0
  rw [map_sub, map_sub, e ⟨_, d.1⟩ p, e ⟨_, d.2⟩ p, sub_self, sub_self, smul_zero, add_zero]

/-- Only the index of the real smears changes. In particular the vacuum,
Hilbert space, translations, and common smooth domain are identical. -/
def fields (h : SYM T) : XuGap.PointMultiplet M.Z.fields.susy (Lab T) Compact where
  fz i := M.F.fz i.val
  cX := M.F.cX
  common i := M.F.common i.val
  smear i := M.F.smear i.val
  detects := separates M h
  Q := M.F.Q
  bar := M.F.bar
  deriv := M.F.deriv
  hQ i := M.F.hQ i.val
  hbar i := M.F.hbar i.val
  hd i := M.F.hd i.val
  J := M.F.J
  X := M.F.X
  Xstar := M.F.Xstar
  Bstar := M.F.Bstar
  hJ i := M.F.hJ i.val
  hX i := M.F.hX i.val
  hStar i := M.F.hStar i.val
  hEven i := M.F.hEven i.val
  curl i := M.F.curl i.val

def chart : XuGap.MultipletChart M.Z (fields M h) where
  test := restrict M.C.test
  label := M.C.label
  sample f hf p v := by
    change M.F.smear (restrict M.C.test f).1.val p v +
      Complex.I • M.F.smear (restrict M.C.test f).2.val p v = _
    rw [(restrict_eq M.test f hf).1, (restrict_eq M.test f hf).2]
    exact M.C.sample f hf p v

theorem all_tests : (chart M h).allTests := onto M.test

theorem real_tests : (chart M h).realTests := by
  intro f hf hr p a
  change M.F.smear (restrict M.C.test f).2.val p a = 0
  rw [(restrict_eq M.test f hf).2]
  exact WardProof.FrameExists.realTests M f hf hr p a

theorem names : (chart M h).exhausts := by
  rintro ⟨p,v⟩
  refine ⟨v, fun f hf => ?_⟩
  rw [M.parity]
  have a := (chart M h).sample f hf p v
  change _ = (M.Z.fields.smear (M.C.label p v) f).act at a
  rw [M.label] at a
  exact a

variable (R : Frame M)

def lorentz : XuGap.PointLorentz (chart M h) R.B where
  act := R.R.act
  field := R.R.field
  axial := R.R.axial
  left := R.R.left
  right := R.R.right
  charge := R.R.charge

def parity : XuGap.PointParity (lorentz M h R) where
  sign := R.P.sign
  test i := R.P.test i.val
  label := R.P.label
  rotate := R.P.rotate

theorem smear_eq (f : RealTest) (p : Bool) (v : Lab T) :
    M.F.smear f p v = sm M.toBase h f.val p v := by
  obtain ⟨⟨V,z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change M.F.smear f p (lab T V z) = sm M.toBase h f.val p (lab T V z)
  rw [sm_lab]
  exact tr_eq M.toBase (M.smear f p V z)

theorem paired (v : Lab T) : pairedAt (fields M h) v (st h v) := by
  intro f p x y
  change ⟪(M.F.smear f.val p v x : T.H),(y : T.H)⟫_ℂ =
    ⟪(x : T.H),(M.F.smear f.val p (st h v) y : T.H)⟫_ℂ
  have t := sm_adj M.toBase (Proof.AdjointAlgebra Proof.RealFormDense) h f.val.val p v x y
  have eq : cj f.val.val = f.val.val := by
    ext z
    exact f.val.property z
  rw [eq] at t
  rw [smear_eq M h, smear_eq M h]
  exact t

theorem dagger : XuGap.FieldDagger (fields M h) (st h) where
  adj f t v := paired M h v f t
  derivative i j v := by
    apply (fields M h).detects
    intro f t
    exact (paired M h _ f t).unique (paired_derivative _ i j (paired M h v) f t)

end SectorGap.CompactChart

#print axioms SectorGap.CompactChart.original_not_all
#print axioms SectorGap.CompactChart.extended_zero
#print axioms SectorGap.CompactChart.detection
#print axioms SectorGap.CompactChart.separates
#print axioms SectorGap.CompactChart.all_tests
#print axioms SectorGap.CompactChart.real_tests
#print axioms SectorGap.CompactChart.names
#print axioms SectorGap.CompactChart.dagger
