import ActualOldExteriorWedgeAnticommutator432

/-! Exact actual physical wedge range for any nonzero complex direction,
and hence a real direction preimage of every complex three-form at harmonic. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldThreeFormWedgeRange432 (n:Fin 4→ℂ)(hn:n≠0)(z:HistFace 3→ℂ)
    (hz:(actualOldExteriorLinearWedge432 3 n).mulVec z=0):
    ∃u:HistFace 2→ℂ,(actualOldExteriorLinearWedge432 2 n).mulVec u=z:=by
  classical
  obtain ⟨a,ha⟩:∃a,n a≠0:=by
    by_contra h
    push_neg at h
    exact hn (funext h)
  let C:=actualOldExteriorInsertionTranspose432 2 a
  let E:=actualOldExteriorLinearWedge432 2 n
  let D:=actualOldExteriorLinearWedge432 3 n
  let B:=actualOldExteriorInsertionTranspose432 3 a
  have h: E*C+B*D=n a • (1:Matrix (HistFace 3) (HistFace 3) ℂ):=
    actualOldExteriorWedgeAnticommutator432 n a
  have he:=congrArg (fun A:Matrix (HistFace 3) (HistFace 3) ℂ=>A.mulVec z) h
  change (E*C+B*D).mulVec z=(n a • (1:Matrix (HistFace 3) (HistFace 3) ℂ)).mulVec z at he
  rw [Matrix.add_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,
    add_zero,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  refine ⟨(n a)⁻¹ • C.mulVec z,?_⟩
  change E.mulVec ((n a)⁻¹ • C.mulVec z)=z
  rw [Matrix.mulVec_smul,he,smul_smul,inv_mul_cancel₀ ha,one_smul]

theorem actualOldThreeFormRealHarmonicRange432 (z:HistFace 3→ℂ):
    ∃n:Fin 4→ℝ, n≠0 ∧ ∃u:HistFace 2→ℂ,
      (actualOldExteriorLinearWedge432 2 (fun i=>(n i:ℂ))).mulVec u=z:=by
  obtain ⟨n,hn,hh⟩:=actualOldThreeFormRealClosedDirection432 z
  refine ⟨n,hn,actualOldThreeFormWedgeRange432 (fun i=>(n i:ℂ)) ?_ z hh⟩
  intro h
  apply hn
  funext i
  have hi:=congrFun h i
  change (n i:ℂ)=0 at hi
  change n i=0
  exact_mod_cast hi

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldThreeFormWedgeRange432
#print axioms Step17Source.Occupied.HardTwo.actualOldThreeFormRealHarmonicRange432
