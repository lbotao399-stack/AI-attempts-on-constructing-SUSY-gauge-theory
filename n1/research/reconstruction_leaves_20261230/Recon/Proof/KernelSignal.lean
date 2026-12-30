import Recon.Proof.KernelTurned

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

theorem upd0 {L : Type} [Zero L] (V W : L) : update ![0, W] 0 V = ![V, W] := by funext i; fin_cases i <;> simp
theorem upd1 {L : Type} [Zero L] (V W : L) : update ![V, 0] 1 W = ![V, W] := by funext i; fin_cases i <;> simp

/-- A multilinear map in two variables as a bilinear map. -/
def two {T : Theory} (M : MultilinearMap ℂ (fun _ : Fin 2 => T.L) ℂ) : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun V W => M ![V, W])
    (fun V V' W => by have := M.map_update_add ![0, W] 0 V V'; rwa [upd0, upd0, upd0] at this)
    (fun c V W => by have := M.map_update_smul ![0, W] 0 c V; rwa [upd0, upd0] at this)
    (fun V W W' => by have := M.map_update_add ![V, 0] 1 W W'; rwa [upd1, upd1, upd1] at this)
    (fun c V W => by have := M.map_update_smul ![V, 0] 1 c W; rwa [upd1, upd1] at this)

theorem two_away {T : Theory} {l : Word T.L} {r : ℝ} (hr : ∀ f ∈ tests l, ∀ x : E4, ‖x‖ < r → x ∉ tsupport f) {p : E4 × E4} (hp : p ∈ Near r) :
    ![p.1, p.2] ∈ Away l 2 := by
  refine ⟨fun i j e => ?_, fun i f hf => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at e ⊢
    · exact hp.1 e
    · exact hp.1 e.symm
  · fin_cases i
    · exact hr f hf _ hp.2.1
    · exact hr f hf _ hp.2.2

theorem signal_of_insert (ins : PointInsert) : SignalExists := by
  intro T K ω cl rep l sl hl
  obtain ⟨r, r0, hr⟩ := ball_free (tests l) hl
  obtain ⟨G, G1, -, -, G2⟩ := ins T K ω cl rep 2 l sl
  obtain ⟨H, H1, -, -, H2⟩ := ins T K ω cl rep 2 [] ⟨by simp [tests], by simp [tests]⟩
  have mp (p : E4 × E4) (hp : p ∈ Near r) : ![p.1, p.2] ∈ Away ([] : Word T.L) 2 := two_away (r := r) (by simp [tests]) hp
  have c : Continuous fun p : E4 × E4 => ![p.1, p.2] := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  refine ⟨r, r0, fun x y => two (G ![x, y]) - ω l • two (H ![x, y]), fun x y hp V W f g hf hg => ?_, fun V W => ?_⟩
  · have sh : ∀ i, ShrinksTo (![x, y] i) (![f, g] i) := fun i => by fin_cases i <;> assumption
    have a := G2 _ (two_away hr hp) ![V, W] ![f, g] sh
    have b := H2 _ (mp _ hp) ![V, W] ![f, g] sh
    have e : (two (G ![x, y]) - ω l • two (H ![x, y])) V W = G ![x, y] ![V, W] - H ![x, y] ![V, W] * ω l := by
      simp [two, mul_comm]
    rw [e]
    simpa [List.ofFn_succ] using a.sub (b.mul_const (ω l))
  · have a := (G1 ![V, W]).comp c.continuousOn fun p hp => two_away hr hp
    have b := (H1 ![V, W]).comp c.continuousOn fun p hp => mp p hp
    refine (a.sub (b.mul (continuousOn_const (c := ω l)))).congr fun p _ => ?_
    simp [two, mul_comm]

theorem number_of_insert (ins : PointInsert) : NumberKernel := by
  intro T K ω cl rep
  classical
  obtain ⟨H, H1, H3, -, H2⟩ := ins T K ω cl rep 2 [] ⟨by simp [tests], by simp [tests]⟩
  have aw {x y : E4} (h : x ≠ y) : ![x, y] ∈ Away ([] : Word T.L) 2 :=
    ⟨fun i j e => by
      fin_cases i <;> fin_cases j <;> simp at e ⊢
      · exact h e
      · exact h e.symm, by simp [tests]⟩
  have c : Continuous fun p : E4 × E4 => ![p.1, p.2] := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  refine ⟨fun x y => if x = y then 0 else two (H ![x, y]), fun V W x y h f g hf hg => ?_, fun V W => ?_, fun A B hA hB x y x' y' hx hy V W => ?_⟩
  · have sh : ∀ i, ShrinksTo (![x, y] i) (![f, g] i) := fun i => by fin_cases i <;> assumption
    simpa [List.ofFn_succ, if_neg h, two] using H2 _ (aw h) ![V, W] ![f, g] sh
  · refine ((H1 ![V, W]).comp c.continuousOn fun p hp => aw hp).congr fun p hp => ?_
    have hp : p.1 ≠ p.2 := hp
    simp [if_neg hp, two]
  · by_cases h : x = y
    · subst h
      have : x' = y' := by rw [← mv_of (g := (A, B)) hx, ← mv_of (g := (A, B)) hy]
      simp [this]
    · have h' : x' ≠ y' := by
        obtain ⟨R, hR⟩ := exists_rotation A B hA hB
        rw [← mv_of (g := (A, B)) hx, ← mv_of (g := (A, B)) hy, mv_of (g := (A, B)) (hR x), mv_of (g := (A, B)) (hR y)]
        exact fun e => h (R.injective e)
      have k := cl.rot 2 A B hA hB ![x, y] ![x', y'] (aw h).1 (fun j => by fin_cases j <;> assumption) ![V, W]
      beta_reduce
      rw [if_neg h, if_neg h', H3 rfl]
      change K 2 _ _ = K 2 _ _
      rw [← k]; congr 1; funext i; fin_cases i <;> rfl

end Recon.Regular
#print axioms Recon.Regular.signal_of_insert
#print axioms Recon.Regular.number_of_insert
