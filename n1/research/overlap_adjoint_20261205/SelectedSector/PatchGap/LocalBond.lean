import PatchGap.WeakBond

/-! The physical noise comparison and nonincidence identity after rotating back at the tested active link. The error outside the potential reads is exactly zero. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)
open Filter Topology
open ActualU1GaugeAdmissionU01
variable (g : Site n → SU2)
variable {F C : ℕ} {δ : ℝ} {Q : Config n → SU2}

def Bond.cost (b : Bond S T I) (F C : ℕ) := 3 * ∑ i, (b.estimate (max F C)).c i

theorem Predictor.close (a : p.branch V Q) (h : p.WeakPatch V g F C δ) (x : Coordinate n) :
    |(∑ i, rot ((g x.1.1)⁻¹*g p.start) x.2 i * rightRead Q V i z) -
      component (fun e => rot (g e.1)) x p.flat z| ≤ p.b.cost F C * δ := by
  rw [p.rotate V z g a h,back g z x p.entries]
  exact contract g z x _ _ _ (fun i j => p.estimate V (z.1,j) g h i)

theorem Predictor.outside (a : p.branch V Q) (h : p.WeakPatch V g F C δ)
    (bad : z.1 ∉ p.links) (x : Coordinate n) :
    (∑ i, rot ((g x.1.1)⁻¹*g p.start) x.2 i * rightRead Q V i z) =
      component (fun e => rot (g e.1)) x p.flat z := by
  rw [p.rotate V z g a h,back g z x p.entries]
  have eq (i j : Fin 3) : p.read (gauge g V) i (z.1,j) = p.flat (spike i (z.1,j)) := by
    rw [← flat_read,p.read_zero _ (z.1,j) bad,p.read_zero 1 (z.1,j) bad]
  simp only [eq]

theorem Predictor.unread (a : p.branch V Q) (h : p.WeakPatch V g F C δ)
    (bad : z.1 ∉ p.links) (c : Fin 3) : rightRead Q V c z = 0 := by
  have e := p.rotate V z g a h ((p.start,0),c)
  have q (i j : Fin 3) : p.read (gauge g V) i (z.1,j) = 0 := p.read_zero (gauge g V) (z.1,j) bad i
  rw [inv_mul_cancel,rot_one] at e
  simp only [q,mul_zero,Finset.sum_const_zero,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true] at e
  exact e

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Bond.cost
#print axioms XuGap.PatchGap.Predictor.close
#print axioms XuGap.PatchGap.Predictor.outside
#print axioms XuGap.PatchGap.Predictor.unread
