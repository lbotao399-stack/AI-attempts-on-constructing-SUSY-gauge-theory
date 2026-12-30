import OrderedMass.Berezin

/-! Finite jets with coefficients in the original lattice observable space. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]

def jets (n : ℕ) [NeZero n] : Submodule ℂ (ℝ → Config n → Obs n) :=
  Submodule.span ℂ {A | ∃ p : ℂ[X], ∃ B ∈ Good n, A = fun t : ℝ => p.eval (t:ℂ) • B}

theorem jet {B : Config n → Obs n} (p : ℂ[X]) (h : B ∈ Good n) :
    (fun t : ℝ => p.eval (t:ℂ) • B) ∈ jets n :=
  Submodule.subset_span ⟨p,B,h,rfl⟩

theorem jet_const {B : Config n → Obs n} (h : B ∈ Good n) :
    (fun _ : ℝ => B) ∈ jets n := by
  simpa using jet 1 h

theorem jet_one : (1 : ℝ → Config n → Obs n) ∈ jets n :=
  jet_const (good_const 1)

theorem jet_mul {A B : ℝ → Config n → Obs n} (hA : A ∈ jets n) (hB : B ∈ jets n) :
    A * B ∈ jets n := by
  have h := Submodule.mul_mem_mul hA hB
  unfold jets at *
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨p,a,ha,rfl⟩, _, ⟨q,b,hb,rfl⟩, rfl⟩
  refine ⟨p*q, a*b, good_mul ha hb, ?_⟩
  funext t
  rw [eval_mul]
  exact smul_mul_smul_comm (p.eval (t:ℂ)) a (q.eval (t:ℂ)) b

theorem jet_prod (l : List (ℝ → Config n → Obs n)) (h : ∀ A ∈ l, A ∈ jets n) :
    l.prod ∈ jets n := by
  induction l with
  | nil => exact jet_one
  | cons B l ih =>
    rw [List.prod_cons]
    exact jet_mul (h _ (by simp)) (ih fun A hA => h _ (by simp [hA]))

theorem jet_good {A : ℝ → Config n → Obs n} (h : A ∈ jets n) (t : ℝ) :
    A t ∈ Good n := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,B,hB,rfl⟩ := hx
    exact (Good n).smul_mem _ hB
  | zero => exact (Good n).zero_mem
  | add a b _ _ ih jh => exact (Good n).add_mem ih jh
  | smul r x _ ih => exact (Good n).smul_mem r ih

#print axioms OrderedMass.jets
#print axioms OrderedMass.jet
#print axioms OrderedMass.jet_const
#print axioms OrderedMass.jet_one
#print axioms OrderedMass.jet_mul
#print axioms OrderedMass.jet_prod
#print axioms OrderedMass.jet_good

end OrderedMass
end
