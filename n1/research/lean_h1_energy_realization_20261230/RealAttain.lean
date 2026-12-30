import RealPieces
import RealJoin
import RealCalibration
import RealClaim

/-!
# Exact realization of every admissible finite law on the original Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Energy Ward Physical

theorem attainable : Attainable := by
  intro T h e p q ν
  obtain ⟨M⟩ := model_exists h
  letI := sigma_finite e
  have c := class_ref h M p q
  constructor
  · rintro ⟨x,w⟩
    refine ⟨w.1,fun s m a b => ?_⟩
    rw [unique w (represents M.toBase x)]
    exact (c s m).mpr ((ref_null e m).mpr ⟨a,b⟩) x
  · rintro ⟨fin,a⟩
    letI := fin
    obtain ⟨F,k,m,d,z,w⟩ := partition M.toBase (dominated e _ a) c
    letI := k
    choose x law using w
    refine ⟨∑' i, x i,?_⟩
    have eq := join m d z law
    exact eq ▸ represents M.toBase (∑' i, x i)

#print axioms GoT.Realization.attainable
end GoT.Realization
