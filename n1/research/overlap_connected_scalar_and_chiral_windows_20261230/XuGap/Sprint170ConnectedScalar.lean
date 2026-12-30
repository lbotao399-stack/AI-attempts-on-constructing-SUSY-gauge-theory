import XuGap.Sprint170SignedPair
import XuGap.Sprint170SpatialSum
import XuGap.Sprint170FiniteLog

/-! Connected scalar comparison with one fixed normalized numerator.
The perturbation is given by its ordered monomials at each scale.
The Taylor evaluation acts on the full scalar, including the lifted pair. -/
noncomputable section
namespace XuGap.Sprint170
open Finset XuGap.Sprint103

variable {A I F U V S : Type*} [CommRing A] [Algebra ℚ A] [NormedAddCommGroup F]
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup S]
    {d m L B C N t : ℕ} [NeZero d] [NeZero m] [NeZero L]
    {T P D R a b β j : ℝ} {hi : Costs} {x : ℕ → ℝ} {f : PairData U V S}

/-- The degree at least three input is the original whole-chain certificate.
The new quadratic estimate is obtained from the signed recurrence and
operator bounds. In particular the location assumptions are pre-sum. -/
theorem connected_tail (hT : 0 ≤ T)
    (hs : Signed f N) (g : Bounds f x N L j P D R a b)
    (h : Chain hi N ((L : ℝ)^(-(1/100 : ℝ))) j P D β)
    (E : A →ₗ[ℚ] A) (rule : ∀ x y, E (x*y) = E x * y + x * E y)
    (obs ungrade : A →+ F) (decode : ∀ y, ungrade (E y) = obs y)
    (w : I → A) (tags : Finset I) (hw : ∀ i ∈ tags, w i * w i = 0)
    (hom : ∀ i ∈ tags, ∃ k : ℕ, E (w i) = k • w i)
    {M Z z : A} {depth : ℕ} (hz : Z * z = 1) (hn : (1 - M*z)^depth = 0)
    (hp : (1 - factor w tags * (M*z))^depth = 0)
    (level : I → ℕ) (placed : ∀ i ∈ tags, level i ∈ Ico t N)
    (eval : ℕ → S →+ A) (rest : ℕ → A)
    (collect : ∀ s ∈ Ico t N, ∑ i ∈ tags with level i = s, w i =
      eval s (f.scalar s) + rest s)
    (small : ∀ s ∈ Ico t N, Localized (obs (eval s (f.scalar s))) d (m * L^s)
      B C ‖f.scalar s‖ (T * sigma L s ^ 4))
    (large : ∀ s ∈ Ico t N, Localized (obs (rest s)) d (m * L^s)
      B C (hi.W s) (T * higher L s)) :
    let delta := obs (finiteLog depth (factor w tags * (M*z))) - obs (finiteLog depth (M*z))
    let bill := ∑ s ∈ Ico t N, (‖obs (eval s (f.scalar s))‖ + ‖obs (rest s)‖)
    delta = ∑ s ∈ Ico t N, (obs (eval s (f.scalar s)) + obs (rest s)) ∧
    ‖delta‖ ≤ bill ∧
    bill ≤ tailPrice m B C T P D b β * j^2 * ((2 / (L : ℝ))^t / (1 - 2 / (L : ℝ))) := by
  dsimp only
  have eqn := log_change E rule obs ungrade decode w tags hw hom hz hn hp
  rw [← sum_fiberwise_of_maps_to placed w, map_sum] at eqn
  have he : obs (finiteLog depth (factor w tags * (M*z))) - obs (finiteLog depth (M*z)) =
      ∑ s ∈ Ico t N, (obs (eval s (f.scalar s)) + obs (rest s)) := by
    refine eqn.trans (sum_congr rfl ?_)
    intro s hm
    rw [collect s hm, map_add]
  refine ⟨he, ?_, spatial_sum hT (hs.chain g) h
    (fun s => obs (eval s (f.scalar s))) (fun s => obs (rest s)) small large⟩
  rw [he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_add_le _ _)

omit [Algebra ℚ A] in
/-- Recover one ordered coefficient. No degree factorial is charged,
but a zero label weight cannot be inverted. -/
theorem coefficient {G : Type*} [NormedAddCommGroup G]
    (obs : A →+ F) (coord : I → A →+ G) (labels : Finset I) (weight : I → ℝ)
    (positive : ∀ i ∈ labels, 0 < weight i)
    (weighted : ∀ y, ‖obs y‖ = ∑ i ∈ labels, weight i * ‖coord i y‖)
    {u v : A} {K : ℝ} (bound : ‖obs u - obs v‖ ≤ K) {i : I} (hi : i ∈ labels) :
    ‖coord i u - coord i v‖ ≤ K / weight i := by
  rw [← map_sub, weighted] at bound
  rw [← map_sub, le_div_iff₀ (positive i hi), mul_comm]
  exact (single_le_sum (fun k hk => mul_nonneg (positive k hk).le (norm_nonneg (coord k (u-v)))) hi).trans bound

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.connected_tail
#print axioms XuGap.Sprint170.coefficient
