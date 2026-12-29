import CoreLimit

/-!
# Arbitrary ordered pairs on the local core

Only eventual inequality of the two indices is used. Their relative
order may change arbitrarily often.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {m n : I → ℕ} {v : T.U.smooth}

theorem two_limit (h : Inputs T p R g) (x y : Row)
    (left : Tendsto m f atTop) (right : Tendsto n f atTop)
    (apart : ∀ᶠ i in f, m i ≠ n i) (hv : v ∈ T.localVectors) (k : ℕ) :
    Tendsto (fun i => (graph T).p k
      (localized T g x (m i) (localized T g y (n i) v) -
        charge T x (charge T y v))) f (nhds 0) := by
  let S : Finset Bool := Finset.univ
  let σ : I → Bool → ℕ := fun i b => if b then n i else m i
  let q : Bool → Row := fun b => if b then y else x
  have diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set Bool) := by
    filter_upwards [apart] with i hi
    rintro (_|_) _ (_|_) _ a <;> simp_all [σ,Ne.symm hi]
  have grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop := by
    rintro (_|_) _
    · exact left
    · exact right
  have hf : ∀ j ∈ [false,true], j ∉ S → Polynomial T 1 :=
    fun j _ a => (a (Finset.mem_univ j)).elim
  have t := core_limit (F := fun _ => 1) (w := [false,true]) h
    (by decide) (by exact Finset.univ_nonempty) q hf diff grow hv k
  simpa only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,S,
    Finset.mem_univ,if_true, mul_one, Module.End.mul_apply] using t

#print axioms LocalCharge.two_limit
end LocalCharge
