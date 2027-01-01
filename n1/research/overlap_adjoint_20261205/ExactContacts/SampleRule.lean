import ExactContacts.CentralRule

/-!
# Finite extraction of the first possible coefficient
-/

noncomputable section
namespace ExactContacts.Sampling

open Finset
variable {m j d : ℕ} {x : ℝ}
variable {k : ℕ} {f g : ℝ → ℝ}

def sample (m k : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ nodes m, weight m j * (f (node m j) / node m j ^ k)

theorem sample_zero : sample m k (fun _ => 0) = 0 := by simp [sample]

theorem sample_scale (a : ℝ) :
    sample m k (fun z => a * f z) = a * sample m k f := by
  simp only [sample,Finset.mul_sum,mul_div_assoc,mul_left_comm a]

theorem sample_sum {I : Type} [Fintype I] (F : ℝ → I → ℝ) :
    sample m k (fun z => ∑ i, F z i) = ∑ i, sample m k (fun z => F z i) := by
  simp only [sample,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_comm

theorem sample_congr (h : ∀ z, 0 < z → z ≤ 1 → f z = g z) :
    sample m k f = sample m k g := by
  by_cases p : 0 < m
  · refine sum_congr rfl fun j a => ?_
    obtain ⟨u,v⟩ := positive_node p a
    have w : (0:ℝ) < m := by exact_mod_cast p
    rw [h _ (lt_of_lt_of_le (by positivity) u) v]
  have : m = 0 := by omega
  simp [sample,nodes,this]

theorem sample_power (a : d < m) (c : ℝ) :
    sample m k (fun z => z^(k+d)*c) = (0:ℝ)^d*c := by
  rw [← quadrature a,Finset.sum_mul]
  refine sum_congr rfl fun j t => ?_
  have p : 0 < m := by omega
  have w : (0:ℝ) < m := by exact_mod_cast p
  have b : 0 < node m j := lt_of_lt_of_le (by positivity) (positive_node p t).1
  dsimp only
  rw [pow_add,mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ b.ne'),mul_assoc]

theorem sample_leading (p : 0 < m) (c : ℝ) :
    sample m k (fun z => z^k*c) = c := by
  simpa using sample_power (k:=k) p c

theorem sample_higher (p : k < d) (h : d < m) (c : ℝ) :
    sample m k (fun z => z^d*c) = 0 := by
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le p.le
  rw [e,sample_power (by omega : l < m),zero_pow (by omega : l ≠ 0),zero_mul]

end ExactContacts.Sampling
