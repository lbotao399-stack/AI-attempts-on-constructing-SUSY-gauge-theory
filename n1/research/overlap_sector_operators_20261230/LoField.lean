import LoClaim
import AmAt
import GoT.Lib.Labels
import GoT.Lib.Lorentz

/-!
# Compactly supported fields after a Lorentz transformation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum
namespace LorentzCorner
variable {T : Theory}

theorem pb_compact (A : SL2) {f : Test} (c : HasCompactSupport f) :
    HasCompactSupport (pb A f) :=
  c.comp_homeomorph (Lorentz.lorE A⁻¹).toHomeomorph

theorem field (s : Covariant T) (A : SL2) (V : T.L) (f : Test) (c : HasCompactSupport f) :
    ∃ Y ∈ localPoly T, lo T A * T.field V f = Y * lo T A := by
  let A' : SL2 := ⟨A.1.map conj, by
    have h := A.2
    rw [Matrix.det_fin_two] at h ⊢
    simp only [Matrix.map_apply, ← map_mul, ← map_sub, h, map_one]⟩
  refine ⟨_,field_poly T (T.rot (A,A') V) _ (pb_compact A c),?_⟩
  ext v
  refine s V A A' f (pb A f) rfl (fun x => ?_) v
  change f (lorentz A⁻¹ (lorentz A x)) = f x
  rw [lorentz_inv]

theorem words (s : Covariant T) (A : SL2) (l : List (T.L × Test)) (c : CompactWord (T := T) l) :
    ∃ Y ∈ localPoly T, lo T A * word T l = Y * lo T A := by
  induction l with
  | nil => exact ⟨_,unit_poly T, by simp [word]⟩
  | cons a l ih =>
    obtain ⟨X,b,q⟩ := field s A a.1 a.2 (c _ (List.mem_cons_self ..))
    obtain ⟨Y,d,e⟩ := ih (fun r h => c r (List.mem_cons_of_mem _ h))
    refine ⟨_,mul_poly b d,?_⟩
    change lo T A * (T.field a.1 a.2 * word T l) = (X * Y) * lo T A
    rw [← mul_assoc,q,mul_assoc,e,mul_assoc]

theorem transport (s : Covariant T) (A : SL2) {X : Module.End ℂ T.U.smooth}
    (p : X ∈ localPoly T) : ∃ Y ∈ localPoly T, lo T A * X = Y * lo T A := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem X h =>
    obtain ⟨l,c,rfl⟩ := h
    exact words s A l c
  | zero => exact ⟨0,(localPoly T).zero_mem,by simp⟩
  | add X Y _ _ i j =>
    obtain ⟨B,d,u⟩ := i
    obtain ⟨C,e,v⟩ := j
    exact ⟨_, (localPoly T).add_mem d e,by rw [mul_add,u,v,add_mul]⟩
  | smul c X _ i =>
    obtain ⟨B,d,u⟩ := i
    exact ⟨_, (localPoly T).smul_mem c d,by rw [mul_smul_comm,u,smul_mul_assoc]⟩

#print axioms LorentzCorner.pb_compact
#print axioms LorentzCorner.field
#print axioms LorentzCorner.words
#print axioms LorentzCorner.transport
end LorentzCorner
