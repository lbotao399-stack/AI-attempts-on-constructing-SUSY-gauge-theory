import OrderedMass.Reading
import OrderedMass.Short

/-! Finite analytic coefficient changes and their ordered products. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]
open Metric
variable {R : ℝ} {A B : ℂ → Config n → Obs n}

def mix (n : ℕ) [NeZero n] (R : ℝ) : Submodule ℂ (ℂ → Config n → Obs n) :=
  Submodule.span ℂ {A | ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 R) ∧
    ∃ B ∈ Good n, A = fun t => g t • B}

theorem term {g : ℂ → ℂ} (hg : DiffContOnCl ℂ g (ball 0 R)) {V : Config n → Obs n}
    (hv : V ∈ Good n) : (fun t => g t • V) ∈ mix n R :=
  Submodule.subset_span ⟨g,hg,V,hv,rfl⟩

theorem fixed {V : Config n → Obs n} (hv : V ∈ Good n) : (fun _ : ℂ => V) ∈ mix n R := by
  simpa using term (g := fun _ => 1) (R := R) diffContOnCl_const hv

theorem mixed_one : (1 : ℂ → Config n → Obs n) ∈ mix n R :=
  fixed (good_const _)

theorem mixed_mul (hA : A ∈ mix n R) (hB : B ∈ mix n R) : A * B ∈ mix n R := by
  have h := Submodule.mul_mem_mul hA hB
  unfold mix at *
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨p,hp,a,ha,rfl⟩, _, ⟨q,hq,b,hb,rfl⟩, rfl⟩
  refine ⟨fun t => p t * q t,hp.smul hq,a*b,good_mul ha hb,?_⟩
  funext t
  exact smul_mul_smul_comm (p t) a (q t) b

theorem mixed_prod (l : List (ℂ → Config n → Obs n)) (h : ∀ A ∈ l, A ∈ mix n R) :
    l.prod ∈ mix n R := by
  induction l with
  | nil => exact mixed_one
  | cons B l ih =>
    rw [List.prod_cons]
    exact mixed_mul (h _ (by simp)) (ih fun A hA => h _ (by simp [hA]))

theorem mixed_good (h : A ∈ mix n R) (s : ℂ) : A s ∈ Good n := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,_,B,hB,rfl⟩ := hx
    exact (Good n).smul_mem _ hB
  | zero => exact (Good n).zero_mem
  | add a b _ _ ih jh => exact (Good n).add_mem ih jh
  | smul r x _ ih => exact (Good n).smul_mem r ih

#print axioms OrderedMass.mix
#print axioms OrderedMass.term
#print axioms OrderedMass.fixed
#print axioms OrderedMass.mixed_one
#print axioms OrderedMass.mixed_mul
#print axioms OrderedMass.mixed_prod
#print axioms OrderedMass.mixed_good

end OrderedMass
end
