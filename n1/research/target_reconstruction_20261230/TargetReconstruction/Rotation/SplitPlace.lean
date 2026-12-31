import TargetReconstruction.Rotation.SplitMirror
import TargetReconstruction.Rotation.SplitMass

/-! A common displacement into the past for the whole sign orbit. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


variable {Γ : Finset Lift} {k : ℕ} {x : Fin k → Space} {R : ℝ}

def Fits (x : Fin k → Space) (R : ℝ) := 0 < R ∧ ∀ j i, |x j i| < R / 2

lemma fits (x : Fin k → Space) : ∃ R, Fits x R := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun p : Fin k × Ix => |x p.1 p.2|)).bddAbove
  refine ⟨2*(|b|+1),by positivity,fun j i => ?_⟩
  have t : |x j i| ≤ b := h ⟨(j,i),rfl⟩
  linarith [le_abs_self b]

def place (R : ℝ) (w : Dots V) := pushed (-ray (R/2)) w

def orbit (o : Ops V) (d : Frame) (R : ℝ) (x : Fin k → Space) (u : Fin k → V) (q : Lift) :=
  place R (rot o d (signed o q x u))

lemma orbit_past (o : Ops V) (d : Frame) (h : Fits x R) (hx : Generic x)
    (hg : IsSigns Γ) (u : Fin k → V) (q : Lift) (hq : q ∈ Γ) :
    Past' (orbit o d R x u q) := by
  have a := d.signs 3
  have b := ((hg _).mp hq).1 (d.π 3)
  simp only [Past',orbit,place,pushed,rot,signed,List.map_ofFn,List.nodup_ofFn,
    List.mem_ofFn]
  constructor
  · intro i j e
    apply hx (d.π 3)
    rcases a with a|a <;> rcases b with b|b <;> simpa [a,b,Frame.apply] using e
  · rintro _ ⟨j,rfl⟩
    have e := abs_lt.mp (h.2 j (d.π 3))
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b,Frame.apply] <;> linarith

lemma push_sep {w : Dots V} (hw : Sep w) (a : Space) : Sep (pushed a w) :=
  List.pairwise_map.mpr (hw.imp fun ne e => ne (add_right_cancel e))

lemma place_eq (ha : RightAngles o G) {w v : Dots V} (hw : Past' (place R w))
    (hv : Past' (place R v)) {a : Space} (ea : 0 ≤ a 3) :
    kernel o G (place R w) (place R v) a = dots G (mirrored o w ++ pushed (flip a - ray R) v) ∧
    Sep (mirrored o w ++ pushed (flip a - ray R) v) := by
  have hs := separated (o := o) hw (hv.push (a := flip a) (by simpa))
  have e : pushed (-ray (R/2)) (mirrored o (place R w) ++ pushed (flip a) (place R v)) =
      mirrored o w ++ pushed (flip a - ray R) v := by
    rw [push_app,place,place,mirror_push,push_push,push_push,push_push]
    simp only [ray,Cone.flip_neg,Cone.flip_smul,Cone.flip_axis,smul_neg,neg_neg,add_neg_cancel,push_zero]
    congr 2; module
  rw [← e]
  exact ⟨(translate ha hs _).symm,push_sep hs _⟩

def coef (ρ σ : Ix) (q : Lift) : ℂ := ↑(q.2 ρ * q.2 σ)

lemma orbit_eq (ha : RightAngles o G) (d : Frame) (h : Fits x R) (hx : Generic x)
    (hg : IsSigns Γ) (u : Fin k → V) (ρ σ : Ix) {a : Space} (ea : 0 ≤ a 3)
    (p : Space) (e : flip a - ray R = d.f p) :
    cross o G Γ (orbit o d R x u) (coef ρ σ) (coef ρ σ) a =
      chi ρ σ (d.π 3) * wordPair o G Γ ρ σ x u p := by
  unfold cross wordPair
  rw [shift_sum d hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have past := orbit_past o d h hx hg u
  obtain ⟨k1,k2⟩ := place_eq ha (past _ (shift_mem d hg hq)) (past _ hj) ea
  rw [e,mirror_signed] at k1 k2
  rw [orbit,orbit,k1,rotatePair ha _ _ _ _ k2]
  simp [coef,shiftQ,chi]; ring

lemma orbit_axis (ha : RightAngles o G) (d : Frame) (h : Fits x R) (hx : Generic x)
    (hg : IsSigns Γ) (u : Fin k → V) (ρ σ : Ix) {t : ℝ} (ht : R ≤ t) :
    ‖cross o G Γ (orbit o d R x u) (coef ρ σ) (coef ρ σ) (ray (t-R))‖ =
    ‖wordPair o G Γ ρ σ x u ((-(d.s 3 * t)) • axis (d.π 3))‖ := by
  rw [orbit_eq ha d h hx hg u ρ σ (by simpa using sub_nonneg.mpr ht)
    ((-(d.s 3 * t)) • axis (d.π 3)) (by
      rw [Frame.axis,ray,Cone.flip_smul,Cone.flip_axis,ray]
      rcases d.signs 3 with e|e <;> rw [e] <;> module)]
  rcases chi_sign ρ σ (d.π 3) with e|e <;> simp [e]

end
end TargetReconstruction.Rotation.Split
