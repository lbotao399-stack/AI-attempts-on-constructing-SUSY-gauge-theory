import XuGap.HookProfile

/-!
# The dimensionless real test, as a Schwartz function

Here I runs over all 64 lower tensor components. The projector
is tested in weak form on tensors of hook symmetry. Signs include
raising the three slots and the overall sign in the definition of L.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

abbrev TripleIndex := HookIdx × HookIdx × HookIdx

def tensorWeight (i j k : HookIdx) : ℝ := -(hookSign i * hookSign j * hookSign k)

def hookComponent (a : HookIdx → ℝ) (p : TripleIndex) : HookFn :=
  tensorWeight p.1 p.2.1 p.2.2 • hookTest 1 a p.1 p.2.1 p.2.2

theorem hookComponent_compact (a : HookIdx → ℝ) (p : TripleIndex) :
    HasCompactSupport (hookComponent a p).val := by
  have h := hookTest_compact zero_lt_one a p.1 p.2.1 p.2.2
  exact h.comp_left (g := fun x => tensorWeight p.1 p.2.1 p.2.2 * x) (mul_zero _)

def realSpaceTest (f : HookFn) (hf : HasCompactSupport f.val) : SpaceTest where
  toFun x := (f.val x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (hook_smooth f)
  decay' k n := by
    let g := fun x => (f.val x : ℂ)
    have hc : HasCompactSupport g := hf.comp_left (g := Complex.ofReal) (by simp)
    have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (hook_smooth f)
    have hs : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n g x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous
      ((continuous_norm.pow k).mul (hg.continuous_iteratedFDeriv hn).norm)
    exact ⟨C,fun x => le_trans (le_abs_self _) (hC x)⟩

theorem realSpaceTest_compact (f : HookFn) (hf : HasCompactSupport f.val) :
    HasCompactSupport (⇑(realSpaceTest f hf) : Momentum → ℂ) :=
  hf.comp_left (g := Complex.ofReal) (by simp)

def hookProfile (a : HookIdx → ℝ) (p : TripleIndex) : SpaceTest :=
  realSpaceTest (hookComponent a p) (hookComponent_compact a p)

theorem hookProfile_compact (a : HookIdx → ℝ) (p : TripleIndex) :
    HasCompactSupport (⇑(hookProfile a p) : Momentum → ℂ) :=
  realSpaceTest_compact _ _

theorem hookProfile_value {R : ℝ} (hr : 0 < R) (a : HookIdx → ℝ)
    (i j k : HookIdx) (x : Momentum) :
    hookProfile a (i,j,k) (R⁻¹ • x) =
    ((tensorWeight i j k * (hookTest R a i j k).val x : ℝ) : ℂ) := by
  rw [hookTest_profile hr]
  rfl

#print axioms XuGap.hookComponent_compact
#print axioms XuGap.realSpaceTest_compact
#print axioms XuGap.hookProfile_compact
#print axioms XuGap.hookProfile_value

end XuGap
