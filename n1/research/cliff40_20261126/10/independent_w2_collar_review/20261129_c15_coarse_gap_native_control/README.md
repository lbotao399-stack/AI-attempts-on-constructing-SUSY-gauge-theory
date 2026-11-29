# C15 first W5 coarse kinetic gap: Schur energy and a native mixed-link obstruction

Pinned N15 `17afe8b9a789252b287ff4faab11af546ad16052:n1/research/october_recovery_20261125/15_majorana_block.md` §§1.1–1.4/Q4 and W5 Proposition P `afa5de471f474bf3beb66b2f3694ff5f44965bc6`. The first-step Gaussian degree-two output is D_c(V)=∫ν_V(dU)D'(U), D'=bI−b²QM^-1Q^T, M=D_W(m;U)+bQ^TQ, with real Q. The next test is Re(D_c(V)+b' Q_c(V)^TQ_c(V)), where Q_c is the N15 next-step transport using the coarse links V. Pointwise conditions for each independently chosen U,V do not follow from bare Q4.

**Exact energy.** For χ arbitrary set ψ=bM^-1Q^Tχ and r=χ−Qψ. Then Mψ=bQ^Tχ and D_Wψ=bQ^Tr. Consequently
  Re ⟨χ,D'χ⟩ = Re ⟨ψ,D_Wψ⟩ + b||r||²
              = m||ψ||² + 1/2 Σ_μ ||(T_μ−1)ψ||² + b||r||² .
This identity holds despite D_W non-self-adjoint. At m=0 the pure Schur real part is nonnegative for every U; averaging preserves this and no more without quantitative information about ν_V. A uniform fine gap Re D_W(0;U)>=κ on a measurable good set gives Re D'_0(U)>=bκ/(b+κ): since ||Q||<=1, weighted Cauchy–Schwarz bounds ||χ||²=||Qψ+r||² <= (1/κ+1/b)(κ||ψ||²+b||r||²).

For m<0 retain the same U and b and assume g_0,g_m positive bare Q4 gaps for M_0,M_m. The resolvent shows ||D'_m−D'_0||<=b²|m|/(g_0g_m), so at the actual m-dependent ν_{V,m}, if ν_{V,m}(good)>=η uniformly in V, the receiver satisfies
  Re(D_c(V)+b'Q_c(V)^TQ_c(V)) >= η bκ/(b+κ) − b²|m|/(g_0g_m).
This valid sufficient criterion ignores possible extra Q_c gap; it cannot prove iteration unless η,κ truly stay positive with scale/cutoff and dominate the shift. At the flat U=I with AP temporal extent N0 one may take κ=1−cos(π/N0) by Fourier mode calculation, which itself decays as N0 grows. Even proving open-set weight at finite volume therefore does not give an iteration gap.

## Exact native pointwise counterexample when Q_c uses independent coarse transport

Take fine lattice (Z/9)^4 with two N15 side-3 blockings ending at one coarse site. Temporal fine AP seam is edge 7→8 (each shortest path from its center stays in one block). Let all fine SU(2) links be identity except seam links, which have adjoint rotation by π around e3. The AP product W is -Ad at the seam and therefore acts as +1 on e1. Every fine W step fixes e1. For any spinor ξ, fine constant ψ=e1⊗ξ obeys D_W(m)ψ=mψ, Q^TQψ=ψ (L^-2=1/9 normalization over 81 sites) and χ=Qψ=9e1⊗ξ constant on the coarse (Z/3)^4. Exact Schur gives D'χ=bm/(m+b) χ, assuming bare gap so m+b>0.

Now choose actual compact coarse link field V with constant spatial direction μ=1 adjoint rotation R by 2π/3 about e3, all other links identity, and put coarse AP seam on temporal edge 1→2. The latter edge is never traversed by shortest center→±1 paths on the sole coarse block. Commuting products yield Pi(0←r)χ∝R^(r_1)e1 independently of path order for r∈{-1,0,1}^4. Since R^-1e1+e1+Re1=0, Q_c(V)χ=0. Thus the pointwise real part of the full candidate receiver has:
  eigenvalue 0 at m=0, and eigenvalue bm/(m+b)<0 at any allowed negative m;
  example m=-1/64,b=1 gives -1/63 while pinned all-field fine Q4 gap remains 5/1728.
Both U and V are legal SU(2) backgrounds; the algebra uses no arbitrary matrices inserted in place of W or Q. This refutes the pointwise upgrade “same bare gap implies next real-part gap even after adding any native Q_c” as a shortcut, NOT an assertion that this particular mismatched pair is granted significant mass by the actual October kernel and not an assertion that the normalized average loses its gap. A genuine proof needs quantitative mixed-law support (e.g. coupling/transport agreement over a sufficient event) or a direct lower-bound analysis of the averaged quadratic form. Finite numerical gap estimates of representative V are not that supplier.

Replay uses exact rational coefficients in Q(sqrt(3)) to verify cutoff/background mode, all 81 coarse offsets and all shortest path orderings in the coarse block, the two native Schur eigenvalues, and the algebra of a concrete nonselfadjoint finite-dimensional Schur energy example.

