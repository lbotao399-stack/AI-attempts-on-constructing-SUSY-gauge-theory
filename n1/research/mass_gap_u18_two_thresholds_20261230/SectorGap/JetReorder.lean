import SectorGap.JetReading

/-!
# Reordering the derivatives on one gluino

First distribute any prefix over the curvature remainder. Each
fermion tail is then shorter by at least two. This permits induction
on the number of derivatives, with arbitrary permutations inside it.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder.Blocks
open scoped ContDiff
namespace SectorGap.LocalOrder.Jets

def front (p : Dirs) (v : Fermion) : Fermion := fun Φ k => Φ.covs p (v Φ k)

theorem differentiate_act (p ds es : Dirs) (ρ μ ν α : Fin 4) :
    front (p ++ [ρ]) (act (gauge ds μ ν) (spin es α)) =
      front p (act (gauge (ρ :: ds) μ ν) (spin es α)) +
      front p (act (gauge ds μ ν) (spin (ρ :: es) α)) := by
  funext Φ k
  have a : ContDiff ℝ ∞ (gauge ds μ ν Φ) := covs_smooth Φ ds (curvature_smooth Φ μ ν)
  have b : ContDiff ℝ ∞ (spin es α Φ k) := covs_smooth Φ es (Φ.ψ_smooth k α)
  simp only [front,Pi.add_apply,covs_append]
  change Φ.covs p (Φ.cov ρ (fun x => cross (gauge ds μ ν Φ x) (spin es α Φ k x))) = _
  rw [cov_cross Φ ρ a b]
  exact covs_add Φ p (cross_smooth (cov_smooth Φ ρ a) b)
    (cross_smooth a (cov_smooth Φ ρ b))

theorem distribute (p ds es : Dirs) (μ ν α : Fin 4)
    (short : ∀ t : Dirs, t.length ≤ p.length + es.length →
      Represents (3 + 2*t.length) (spin t α)) :
    Represents (7 + 2*(p.length + ds.length + es.length))
      (front p (act (gauge ds μ ν) (spin es α))) := by
  induction p using List.reverseRecOn generalizing ds es with
  | nil =>
    have h := (short es (by simp)).gauge_act ds μ ν
    rw [show 7 + 2*(([] : Dirs).length + ds.length + es.length) =
      4 + 2*ds.length + (3 + 2*es.length) by simp; omega]
    exact h
  | append_singleton p ρ ih =>
    simp only [List.length_append,List.length_singleton] at short ⊢
    rw [differentiate_act]
    refine Represents.add ?_ ?_
    · have h := ih (ρ :: ds) es (fun t ht => short t (by omega))
      rw [show 7+2*(p.length+1+ds.length+es.length) =
        7+2*(p.length+(ρ :: ds).length+es.length) by simp only [List.length_cons]; omega]
      exact h
    · have h := ih ds (ρ :: es) (fun t ht => short t (by simp only [List.length_cons] at ht; omega))
      rw [show 7+2*(p.length+1+ds.length+es.length) =
        7+2*(p.length+ds.length+(ρ :: es).length) by simp only [List.length_cons]; omega]
      exact h

theorem exchange_spin (p es : Dirs) (μ ν α : Fin 4) :
    spin (p ++ μ :: ν :: es) α =
      spin (p ++ ν :: μ :: es) α + front p (act (gauge [] μ ν) (spin es α)) := by
  funext Φ k
  have h := covs_smooth Φ es (Φ.ψ_smooth k α)
  simp only [spin,Pi.add_apply,covs_append]
  change Φ.covs p (Φ.cov μ (Φ.cov ν (Φ.covs es (Φ.ψ k α)))) = _
  rw [cov_swap Φ μ ν h]
  exact covs_add Φ p (cov_smooth Φ ν (cov_smooth Φ μ h))
    (cross_smooth (curvature_smooth Φ μ ν) h)

theorem permutation {ds es : Dirs} (h : ds.Perm es) (m : ℕ) (α : Fin 4)
    (short : ∀ t : Dirs, t.length < m → Represents (3 + 2*t.length) (spin t α))
    (p : Dirs) (len : p.length + ds.length = m)
    (a : Represents (3 + 2*m) (spin (p ++ ds) α)) :
    Represents (3 + 2*m) (spin (p ++ es) α) := by
  induction h generalizing p with
  | nil => exact a
  | cons μ h ih =>
    have d := ih (p ++ [μ]) (by simp only [List.length_append,List.length_cons,
      List.length_singleton,List.length_nil] at len ⊢; omega) (by simpa using a)
    simpa using d
  | swap μ ν es =>
    simp only [List.length_cons] at len
    rw [exchange_spin]
    refine a.add ?_
    have d := distribute p [] es μ ν α (fun t ht => short t (by omega))
    rw [show 3 + 2*m = 7 + 2*(p.length + ([] : Dirs).length + es.length) by
      simp only [List.length_nil]; omega]
    exact d
  | trans h g ih ig =>
    exact ig p (by rw [← h.length_eq,len]) (ih p len a)

theorem spin_all (α : Fin 4) (ds : Dirs) :
    Represents (3 + 2*ds.length) (spin ds α) := by
  suffices h : ∀ m, ∀ t : Dirs, t.length = m → Represents (3 + 2*m) (spin t α) from h _ ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro t d
    have a := spin_standard (canonical t) α (canonical_fixed t)
    have e := (canonical_perm t).length_eq.trans d
    rw [e] at a
    exact permutation (canonical_perm t) m α (fun l hl => ih _ hl l rfl) [] (by simpa using e) a

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.differentiate_act
#print axioms SectorGap.LocalOrder.Jets.distribute
#print axioms SectorGap.LocalOrder.Jets.exchange_spin
#print axioms SectorGap.LocalOrder.Jets.permutation
#print axioms SectorGap.LocalOrder.Jets.spin_all
