import StripBound.Wrapping

/-! The antiperiodic signs disappear only after taking the absolute value. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
structure Family (D : Notes tr) (A : Finset Label) : Prop where
  ok : ∀ V ∈ A, V ∈ D.G
  close : ∀ μ, ∀ V ∈ A, D.θ μ V ∈ A

theorem Safe.rearrange {w' : Word} (h : Safe A d δ w) (e : w.Perm w') :
    Safe A d δ w' := by
  refine ⟨fun p hp => h.labels p (e.mem_iff.mpr hp),?_,
    fun μ p hp => h.inside μ p (e.mem_iff.mpr hp)⟩
  exact h.sep.perm e (fun {_ _} h => h.symm)

theorem colored_mem (g : Safe A d δ (v ++ u)) (μ : Fin 4) :
    ∀ s ∈ colored μ u v, s.1.1 ∈ A ∧ s.2 ∈ ({0,direction μ 1} : Finset (Fin 4 → ℤ)) := by
  intro p hp
  rcases List.mem_append.1 hp with hv|hu
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hv
    exact ⟨g.labels z (List.mem_append.mpr (.inl hz)),by simp⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hu
    exact ⟨g.labels z (List.mem_append.mpr (.inr hz)),by simp⟩

theorem turn_abs (c : Conventions D) (g : Family D A) (s : AtSeam D i)
    (hd : 0 < δ) (μ : Fin 4) (k : ℤ) (u v : Word)
    (a : Safe A (tr.side i) δ (u ++ v))
    (b : Safe A (tr.side i) δ
      (slide μ (D.a₀*k) v ++ slide μ (D.a₀*k+tr.side i) u)) :
    ∀ᶠ N in atTop, ‖wordVal D.R D.z i N (u ++ v)‖ =
      ‖wordVal D.R D.z i N (slide μ (D.a₀*k) v ++ slide μ (D.a₀*k+tr.side i) u)‖ := by
  classical
  choose! parity hp using c.parity
  have ht := s A {0,direction μ 1} parity δ (direction μ k)
    (fun V hV => ⟨g.ok _ hV,hp V (g.ok _ hV)⟩) hd
  have perm := List.perm_append_comm (l₁ := u) (l₂ := v)
  have ha := a.rearrange perm
  filter_upwards [ht] with N hn
  have hw := hn (colored μ u v) (colored_mem ha μ)
    (by rw [before]; exact ha.inside.inside)
    (by rw [after];exact b.inside.inside)
  rw [before,after] at hw
  rw [hw,norm_mul,unit_signs,one_mul]
  exact c.perm i N (fun p hv => g.ok _ (a.labels p hv)) perm

theorem turn_value (c : Conventions D) (g : Family D A) (s : AtSeam D i)
    (b : Settled D A i 𝒰) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (hd : 0 < δ) (μ : Fin 4) (k : ℤ) (u v : Word)
    (a : Safe A (tr.side i) δ (u ++ v))
    (a' : Safe A (tr.side i) δ (slide μ (D.a₀*k) v ++ slide μ (D.a₀*k+tr.side i) u)) :
    sizeAt D i 𝒰 (u ++ v) =
      sizeAt D i 𝒰 (slide μ (D.a₀*k) v ++ slide μ (D.a₀*k+tr.side i) u) :=
  tendsto_nhds_unique ((b hd a).norm.congr' (hu (turn_abs c g s hd μ k u v a a')))
    (b hd a').norm

#print axioms StripBound.Family
#print axioms StripBound.Safe.rearrange
#print axioms StripBound.colored_mem
#print axioms StripBound.turn_abs
#print axioms StripBound.turn_value

end StripBound
end
