import Paper.Target
import YM.CF.Lattice.Local
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.Interval

/-! Actual torus max-distance and uniform finite spin/color shell
counting. No infinite-volume approximated kernel or guessed cardinal. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat
open Paper
open scoped BigOperators
variable {N : ℕ+}

def dist (p q : Component N) : ℕ := Paper.distance p.1 q.1

theorem dist_comm (p q : Component N) : dist p q=dist q p :=
  YM.Lattice.separation_comm _ _

@[simp] theorem dist_self (p : Component N) : dist p p=0 :=
  YM.Lattice.separation_self _

theorem dist_triangle (p q r : Component N) : dist p r≤dist p q+dist q r :=
  YM.Lattice.separation_triangle _ _ _

def ball (p : Component N) (r : ℕ) : Finset (Component N) :=
  Finset.univ.filter fun q=>dist p q≤r

abbrev IntBox (r:ℕ) := ↥(Finset.Icc (-(r:ℤ)) (r:ℤ))

def ballEmbed (p : Component N) (r:ℕ) (q:↥(ball p r)) :
    (Fin 4→IntBox r) × Fin 4 × Fin 3 :=
  (fun i=>⟨(YM.Lattice.lift (p.1-q.val.1) i),by
    have hh : (YM.Lattice.lift (p.1-q.val.1) i).natAbs≤r := by
      have hq:dist p q.val≤r := (Finset.mem_filter.mp q.property).2
      exact (YM.Lattice.component_le (p.1-q.val.1) i).trans hq
    apply Finset.mem_Icc.mpr
    omega⟩,q.val.2)

theorem ballEmbed_injective (p : Component N) (r:ℕ) :
    Function.Injective (ballEmbed p r) := by
  intro q z h
  apply Subtype.ext
  apply Prod.ext
  · have hh : YM.Lattice.lift (p.1-q.val.1)=YM.Lattice.lift (p.1-z.val.1) := by
      funext i
      exact congrArg (fun a => (a.1 i).val) h
    have hh' := congrArg (YM.Lattice.wrap N) hh
    simp only [YM.Lattice.wrap_lift] at hh'
    exact sub_right_injective hh'
  · exact congrArg (fun a:(Fin 4→IntBox r) × Fin 4 × Fin 3=>a.2) h

theorem card_IntBox (r:ℕ) : Fintype.card (IntBox r)=2*r+1 := by
  rw [Fintype.card_coe,Int.card_Icc]
  omega

theorem ball_card (p : Component N) (r:ℕ) :
    (ball p r).card≤12*(2*r+1)^4 := by
  have hh := Fintype.card_le_of_injective (ballEmbed p r) (ballEmbed_injective p r)
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,card_IntBox,
    Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  simpa [Nat.mul_comm] using hh

def volumeCost (s:ℝ) : ℝ := ∑' k:ℕ, 12*(2*(k:ℝ)+1)^4 *Real.exp (-s*k)

theorem volume_summable {s:ℝ} (hs:0<s) :
    Summable fun k:ℕ=>12*(2*(k:ℝ)+1)^4*Real.exp (-s*k) := by
  have h (m:ℕ) : Summable fun k:ℕ=>(k:ℝ)^m*Real.exp (-s*k) :=
    Real.summable_pow_mul_exp_neg_nat_mul m hs
  have hsum := ((((h 4).mul_left 192).add ((h 3).mul_left 384)).add
    ((h 2).mul_left 288)).add ((h 1).mul_left 96) |>.add ((h 0).mul_left 12)
  refine hsum.congr ?_
  intro k
  ring

theorem volumeCost_nonneg (s:ℝ) : 0≤volumeCost s :=
  tsum_nonneg fun _=>by positivity

/-- Uniform in the actual side n, finite periodic coordinates and
spin/color. No continuum point count or arbitrary volume hypothesis. -/
theorem uniform_torus_volume (p:Component N) {s:ℝ} (hs:0<s) :
    ∑ q:Component N,Real.exp (-s*dist p q)≤volumeCost s := by
  classical
  let K : ℕ := Finset.univ.sup (dist p)
  have hk (q:Component N) : dist p q≤K :=
    Finset.le_sup (s:=Finset.univ) (f:=dist p) (Finset.mem_univ q)
  calc
    _ = ∑ k∈Finset.range (K+1), ∑ q:Component N,
        if dist p q=k then Real.exp (-s*k) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (by have hq:=hk q; omega))]
    _ ≤ ∑ k∈Finset.range (K+1),12*(2*(k:ℝ)+1)^4*Real.exp (-s*k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      have hh : (Finset.univ.filter fun q:Component N=>dist p q=k).card≤(ball p k).card :=
        Finset.card_le_card (fun q hq=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_eq (Finset.mem_filter.mp hq).2⟩)
      exact_mod_cast hh.trans (ball_card p k)
    _ ≤ volumeCost s := (volume_summable hs).sum_le_tsum _ (fun _ _=>by positivity)

#print axioms dist_triangle
#print axioms ballEmbed_injective
#print axioms ball_card
#print axioms volume_summable
#print axioms uniform_torus_volume
end Step18Aux.LocalHeat
