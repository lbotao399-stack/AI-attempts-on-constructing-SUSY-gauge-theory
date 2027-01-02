import TraceHop
import TraceCut
import TraceEven

/-! # The reflected interior factors are identical half functions

We keep the seam position arbitrary. Reflection changes the time seam
and introduces an overall minus sign on the Hermitian Wilson operator.
Each disappears on the diagonal of the local even trace polynomial.
-/
namespace Paper.Reflection
open YM.CF.Mir
noncomputable section
variable {N : ℕ+} (c d : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2))

theorem traceSite_cut (x : Lattice N) : traceSite d u k U x = traceSite c u k U x :=
  traceSite_signed_perm_pos c d u k U U (Equiv.refl _)
    (fun p => edging c d p.1) (fun _ => edging_n _ _ _) (Equiv.refl _)
    (fun _ => Equiv.refl _) (fun _ _ => rfl) (cut_wilson c d (fermionLinks U)) x

theorem traceSite_reflect (x : Lattice N) :
    traceSite c u k U (coarseMirror x) = traceSite c u k (mirrorFineLinks U) x := by
  have hh := timePull_hermitianWilson c (mirrorCut c) (fermionLinks U)
    (mirrorLinks (fermionLinks U)) (mirrorEquiv N) (mirror_hopping c (fermionLinks U))
  have he (i j : Component N) :
      hermitianWilson c (fermionLinks U) i j =
        -(timeSign i.2.1 * timeSign j.2.1 *
          hermitianWilson (mirrorCut c) (fermionLinks (mirrorFineLinks U))
            (timeComponent (mirrorEquiv N) i) (timeComponent (mirrorEquiv N) j)) := by
    rw [fermionLinks_mirror,← timePull_apply,hh,Matrix.neg_apply,neg_neg]
  have h := traceSite_signed_perm (mirrorCut c) c u k (mirrorFineLinks U) U
    (timeComponent (mirrorEquiv N)) (fun i => timeSign i.2.1)
    (fun i => timeSign_sq _) (mirrorEquiv N)
    (fun _ => Equiv.prodCongr timeSpin (Equiv.refl _)) (fun _ _ => rfl)
    he (coarseMirror x)
  change traceSite c u k U (coarseMirror x) =
    traceSite (mirrorCut c) u k (mirrorFineLinks U) (coarseMirror (coarseMirror x)) at h
  rw [coarseMirror_twice,traceSite_cut c (mirrorCut c)] at h
  exact h

theorem traceInterior_swap (hN : Even N.val) :
    traceSum c u k (mirrorFineLinks U) (traceInterior N 3 (2+k*2) 0 (N.val/2)) =
      traceSum c u k U (traceInterior N 3 (2+k*2) (N.val/2) N.val) :=
  traceInterior_mirror hN c u k U (traceSite_reflect c u k U)

theorem traceStrip_invariant (hN : Even N.val) :
    traceSum c u k (mirrorFineLinks U) (traceStrip N 3 (2+k*2)) =
      traceSum c u k U (traceStrip N 3 (2+k*2)) :=
  traceStrip_mirror hN c u k U (traceSite_reflect c u k U)

theorem traceStrip_reflected_factor (hN : Even N.val) (L : ℝ) :
    let r := 2+k*2
    Real.exp (traceSum c u k U (traceStrip N 3 r)) *
      Real.exp (L - (u/4 * (Matrix.trace
        (localTraceMatrix (hermitianWilson c (fermionLinks U)) k)).re -
        6 * (N.val:ℝ)^4 * Real.log 2)) =
    Real.exp (-traceSum c u k U (traceInterior N 3 r 0 (N.val/2))) *
    Real.exp (-traceSum c u k (mirrorFineLinks U) (traceInterior N 3 r 0 (N.val/2))) *
    Real.exp L := by
  dsimp only
  rw [traceInterior_swap c u k U hN]
  exact traceStrip_factor c u k U 3 L

end
end Paper.Reflection
