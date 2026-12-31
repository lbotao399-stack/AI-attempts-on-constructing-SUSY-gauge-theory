import ChargeLimit.HeatUnequal

/-! Regularized words on a common carrier. Their endpoint readings
converge for any joint approach of all positive radii to zero. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

open Physical

def Shrinks {ι : Type*} (b : Filter ι) (r : ι → ℕ → ℝ) :=
  ∀ i, Tendsto (fun u => r u i) b (𝓝[>] 0)

variable {ι : Type*} {b : Filter ι} {r s : ι → ℕ → ℝ}

lemma Shrinks.tail (hr : Shrinks b r) : Shrinks b (fun u i => r u (i+1)) :=
  fun i => hr (i+1)

def consRadius (t : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => t
  | i+1 => r i

lemma Shrinks.push (hr : Shrinks b r) (hs : Shrinks b s) :
    Shrinks b (fun u => consRadius (r u 0) (s u)) := by
  rintro (_|i)
  · exact hr 0
  · exact hs i

lemma Shrinks.array (hr : Shrinks b r) (k : ℕ) :
    ∀ᶠ u in b, ∀ i : Fin k, Scale (r u i) :=
  eventually_all.mpr fun i => (hr i).eventually eventually_scale

lemma Shrinks.clock (hr : Shrinks b r) (k : ℕ) :
    Tendsto (fun u => clockPoint (fun i : Fin k => r u i)) b (𝓝[tube k] 0) := by
  have ht : Tendsto (fun u => fun i : Fin k => r u i) b (𝓝 (0:Times k)) :=
    tendsto_pi_nhds.mpr fun i => (hr i).mono_right nhdsWithin_le_nhds
  have hu := ((clockPoint_continuous k).tendsto 0).comp ht
  rw [clockPoint_zero] at hu
  exact tendsto_nhdsWithin_iff.mpr ⟨hu,(hr.array k).mono fun u h =>
    clockPoint_mem (fun i => (h i).1)⟩

namespace Rows
variable (A : Rows K) {V : Ends K}

def run : (ℕ → ℝ) → Word → EndOp E
  | _, [] => 1
  | r, (l,f)::w => (A l).regular (r 0) f * run (fun i => r (i+1)) w

lemma run_factors (r : ℕ → ℝ) (w : Word) :
    A.run r w = factors (fun i : Fin w.length =>
      (A (w.get i).1).regular (r i) (w.get i).2) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨l,f⟩
    rw [run,factors_cons,ih]
    rfl

theorem run_limit [CompleteSpace E] (hv : V.Fixed) (hr : Shrinks b r) (w : Word) :
    Tendsto (fun u => V.read (A.run (r u) w)) b (𝓝 ((A.data V).moment w)) := by
  let l (i : Fin w.length) := (w.get i).1
  let f (i : Fin w.length) := (w.get i).2
  obtain ⟨N,C,hb⟩ := A.kernel_bound V l
  have ht := (hb.product_edge (A.provides V l).2 f).comp (hr.clock w.length)
  have hw : tuple l f = w := by simp only [tuple,l,f,Prod.mk.eta,List.ofFn_get]
  rw [hw] at ht
  refine ht.congr' ?_
  filter_upwards [hr.array w.length] with u hu
  rw [run_factors]
  exact (A.regular_read hv l (r:=fun i => r u i) hu f).symm

end Rows
end ChargeLimit.Heat
