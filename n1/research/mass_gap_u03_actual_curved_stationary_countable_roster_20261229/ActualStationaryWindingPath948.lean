import XuGap.ActualStationaryRootGauge948

/-! Genuine closed periodic path either has zero lifted displacement
or traverses at least one full period. This bound precedes the
field read and does not replace winding by small curvature. -/
noncomputable section
namespace XuGap.ActualStationaryWindingPath948
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport

theorem step_abs (s:Step) (i:Fin 4): |stepVector s i|≤1 := by
  unfold stepVector
  split
  · split <;> norm_num
  · norm_num

theorem disp_abs (p:List Step) (i:Fin 4) : |displacement stepVector p i|≤(p.length:ℤ) := by
  induction p with
  | nil=>simp [displacement]
  | cons a p ih=>
    change |stepVector a i + displacement stepVector p i|≤_
    exact (abs_add_le _ _).trans (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith [step_abs a i])

theorem nonzero_period (n:ℕ) (_hn:0<n) (z:ℤ) (hz:z≠0) (hc:(z:ZMod n)=0) :
    (n:ℤ)≤|z| := by
  obtain ⟨k,hk⟩:= (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp hc
  have hK : k≠0:=by intro e; apply hz; simp [hk,e]
  have hK' : 1≤|k| := by
    have h0:=abs_pos.mpr hK
    omega
  rw [hk,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) hK'

theorem winding_length (n:ℕ) (hn:0<n) (p:List Step)
    (hclosed:∀ i:Fin 4,(displacement stepVector p i:ZMod n)=0)
    (hwind:displacement stepVector p≠0) : n≤p.length := by
  classical
  have he : ∃ i:Fin 4, displacement stepVector p i≠0 := by
    by_contra h
    push_neg at h
    exact hwind (funext h)
  obtain ⟨i,hi⟩:=he
  exact_mod_cast (nonzero_period n hn _ hi (hclosed i)).trans (disp_abs p i)

end XuGap.ActualStationaryWindingPath948
end
#print axioms XuGap.ActualStationaryWindingPath948.disp_abs
#print axioms XuGap.ActualStationaryWindingPath948.winding_length
