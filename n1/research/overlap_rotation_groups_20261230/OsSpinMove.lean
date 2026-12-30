import OsSpinClaim
import OsConeWord
import OsPush
import OsDense

/-!
# Readout interchanges the ordered word shifts and the Hilbert space actions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}

theorem space_along {P U} (r : Represents M S P U) (x : tangent) (w : Word R) :
    U x (vector S w) = vector S (along M x w) := by
  letI := S.normed
  letI := S.inner
  letI := S.complete
  have z : x.val 0 = 0 := x.property
  obtain ⟨y,k,m⟩ := r.2.2.2 x.val z.ge w
  have j : (⟨x.val 0,z.ge⟩ : ℝ≥0) = 0 := NNReal.eq z
  rw [j,z,time_zero,sub_zero,r.1.heat.zero,ContinuousLinearMap.one_apply] at m
  rw [m,show y = along M x w from Subtype.ext k]

theorem shift_read {P U} (r : Represents M S P U) (x : tangent) (v : Word R →₀ ℂ) :
    U x (S.read v) = S.read (push (along M x) v) := by
  letI := S.normed
  letI := S.inner
  induction v using generate with
  | zero => simp
  | add u v a b => rw [map_add,map_add,map_add,map_add,a,b]
  | scale c v a => rw [map_smul,map_smul,map_smul,map_smul,a]
  | single w => rw [push_atom];exact space_along r _ _

theorem heat_read {P U} (r : Represents M S P U) (s : ℝ≥0) (v : Word R →₀ ℂ) :
    P s (S.read v) = S.read (push (later M s) v) := by
  letI := S.normed
  letI := S.inner
  induction v using generate with
  | zero => simp
  | add u v a b => rw [map_add,map_add,map_add,map_add,a,b]
  | scale c v a => rw [map_smul,map_smul,map_smul,map_smul,a]
  | single w => rw [push_atom];exact heat_later r _ _

#print axioms OsReflection.space_along
#print axioms OsReflection.shift_read
#print axioms OsReflection.heat_read
end OsReflection
