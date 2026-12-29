import GoT.Compat
import GoT.Lib.Deriv
import GoT.Stmt.FieldTranslation

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.LineDeriv
open Complex Matrix Filter Topology

namespace GoT

theorem Proof.FieldTranslation : Stmt.FieldTranslation := fun T h ν V f => by
  have k := Deriv.gen_field h (EuclideanSpace.single ν 1) V f
  rw [field_dt h, PoincareRep.P, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine (smul_sub _ _ _).symm.trans ?_
  rw [k, smul_neg, ← neg_smul]
  congr 1
  split_ifs <;> simp

end GoT
