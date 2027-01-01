import OrderedLinks.Word

/-! A successive derivative has the first listed generator acting on the outside. Accordingly its exponential is adjacent to the background configuration. Record the existence of each scalar derivative along the nested paths. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {t : ℝ} {V : Config m}
    {h : Fin n → Link m → Fin 3 → ℝ}

def turn (t : ℝ) (h : Link m → Fin 3 → ℝ) (s : ℝ) (V : Config m) : Config m :=
  fun e => HeldChart.link (t • (s • h e)) * V e

def flow (t : ℝ) : {n : ℕ} → (Fin n → Link m → Fin 3 → ℝ) → (Fin n → ℝ) → Config m → Config m
  | 0, _, _, V => V
  | _+1, h, y, V => flow t (Fin.tail h) (Fin.tail y) (turn t (h 0) (y 0) V)

def successive (t : ℝ) (f : Config m → F) :
    {n : ℕ} → (Fin n → Link m → Fin 3 → ℝ) → Config m → F
  | 0, _, V => f V
  | _+1, h, V => deriv (fun s => successive t f (Fin.tail h) (turn t (h 0) s V)) 0

def regular (t : ℝ) (f : Config m → F) :
    {n : ℕ} → (Fin n → Link m → Fin 3 → ℝ) → Config m → Prop
  | 0, _, _ => True
  | _+1, h, V =>
    DifferentiableAt ℝ (fun s => successive t f (Fin.tail h) (turn t (h 0) s V)) 0 ∧
    ∀ᶠ s in 𝓝 0, regular t f (Fin.tail h) (turn t (h 0) s V)

theorem split (h : Fin (n+1) → Link m → Fin 3 → ℝ) (s : ℝ) (y : Fin n → ℝ) :
    flow t h (Fin.cons s y) V = flow t (Fin.tail h) y (turn t (h 0) s V) := by
  rw [flow,Fin.cons_zero,Fin.tail_cons]

theorem slices {p : (Fin (n+1) → ℝ) → Prop} (e : ∀ᶠ y in 𝓝 0, p y) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ y in 𝓝 (0:Fin n → ℝ), p (Fin.cons s y) := by
  have c : Continuous (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n+1) → ℝ)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuous_apply i).comp continuous_snd
  have b := c.tendsto (0,0)
  have z : (Fin.cons (0:ℝ) (0:Fin n → ℝ) : Fin (n+1) → ℝ) = 0 := by
    funext i
    cases i using Fin.cases <;> simp
  rw [nhds_prod_eq,z] at b
  exact (b.eventually e).curry

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.turn
#print axioms XuGap.OrderedLinks.flow
#print axioms XuGap.OrderedLinks.successive
#print axioms XuGap.OrderedLinks.regular
#print axioms XuGap.OrderedLinks.split
#print axioms XuGap.OrderedLinks.slices
