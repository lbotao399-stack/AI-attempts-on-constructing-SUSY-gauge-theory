import Step14FixedPeriodBoxReceiver
import Step14APCoverKernel
namespace Paper.FixedPeriod
open Set Matrix
open scoped Topology SchwartzMap BigOperators
noncomputable section
abbrev PeriodIndex := Fin 4 → ℤ

def oddLabel (l : Paper.Field) : Bool := by
  classical
  exact decide l.fermionic

def physicalPhase (l : Paper.Field) (n : PeriodIndex) : ℂ :=
  Paper.APCoverKernel.phase (oddLabel l) n

theorem periodShift_add (d : ℝ) (n m : PeriodIndex) :
    periodShift d (n+m)=periodShift d n+periodShift d m := by
  ext i
  change d*((n i+m i:ℤ):ℝ)=d*(n i:ℝ)+d*(m i:ℝ)
  rw [Int.cast_add,mul_add]

def periodize (d : ℝ) (l : Paper.Field) (f : Profile) (x : Paper.Space) : ℂ :=
    ∑' n : PeriodIndex, physicalPhase l n * f (fun _ => x+periodShift d n)

theorem periodize_translate_period (d : ℝ) (l : Paper.Field) (f : Profile)
    (x : Paper.Space) (m : PeriodIndex) :
    periodize d l (translate (-periodShift d m) f) x =
      physicalPhase l (-m)*periodize d l f x := by
  have hf (n : PeriodIndex) : translate (-periodShift d m) f (fun _ => x+periodShift d n) =
      f (fun _ => x+periodShift d (n+m)) := by
    change f ((fun _ : Fin 1 => x+periodShift d n)-(fun _ => -periodShift d m))=_
    congr 1
    funext j
    change (x+periodShift d n)- -periodShift d m=x+periodShift d (n+m)
    rw [periodShift_add,sub_neg_eq_add,add_assoc]
  unfold periodize
  simp_rw [hf]
  exact Paper.APCoverKernel.cover_translate (oddLabel l) m (fun n=>f (fun _=>x+periodShift d n))

theorem periodize_eq_single (d : ℝ) (l : Paper.Field) (f : Profile) (x : Paper.Space)
    (h : ∀ n : PeriodIndex, n≠0 → f (fun _ => x+periodShift d n)=0) :
    periodize d l f x=f (fun _ => x) := by
  unfold periodize physicalPhase
  rw [Paper.APCoverKernel.cover_single (oddLabel l) _ h]
  have hz : periodShift d 0=0 := by ext i; simp [periodShift]
  rw [hz,add_zero]

def periodizedProductSource {N : ℕ+} (d a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) : SourceFamily :=
  fun _ l f => latticeCorrelation (N:=N) a β c Z l
    (fun y => ∏j,periodize d (l j) (f j) (y j))

theorem latticeCorrelation_test_scale {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) {k : ℕ} (l : Fin k → Paper.Field)
    (s : ℂ) (f : (Fin k→Paper.Space)→ℂ) :
    latticeCorrelation (N:=N) a β c Z l (fun y => s*f y)=
    s*latticeCorrelation (N:=N) a β c Z l f := by
  unfold latticeCorrelation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  dsimp only
  ac_rfl

theorem periodizedProductSource_periodicNorm {N : ℕ+} (d a β : ℝ)
    (c : SU2→ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) (k : ℕ) (l : Fin k→Paper.Field) :
    PeriodicNorm d (periodizedProductSource (N:=N) d a β c Z k l) := by
  intro n f
  unfold periodizedProductSource
  have hfun : (fun y : Fin k→Paper.Space =>
      ∏ j,periodize d (l j) (translate (-periodShift d (n j)) (f j)) (y j)) =
      (fun y => (∏ j,physicalPhase (l j) (-(n j))) *
        ∏ j,periodize d (l j) (f j) (y j)) := by
    funext y
    simp_rw [periodize_translate_period]
    rw [Finset.prod_mul_distrib]
  rw [hfun,latticeCorrelation_test_scale,norm_mul,norm_prod]
  simp [physicalPhase,Paper.APCoverKernel.phase_norm]

#print axioms periodShift_add
#print axioms periodize_translate_period
#print axioms periodize_eq_single
#print axioms latticeCorrelation_test_scale
#print axioms periodizedProductSource_periodicNorm
end
end Paper.FixedPeriod
