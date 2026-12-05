# B02: positive marked Pf coefficients bound the original exceptional cofactor

Use the canonical massless AP adjoint overlap, actual gauge and collar, and original vacuum normalization \(Z=\int p_D\,d\mu_g\). This is a finite-cutoff exact algebraic and pressure inequality on the literal higher-source exceptional strata, not an estimate that they vanish. No nonzero physical mass is inserted in the observation being compared.

Let \(D\) have \(\operatorname{Re}D=D^\dagger D\), let \(C D\) be its original skew matrix, choose the nonnegative vacuum Pf orientation, and let \(\Gamma,\mathcal J\) be the physical chiral and quaternionic symmetries. A positive Hermitian contact commuting with \(\Gamma,\mathcal J\) preserves the real skew-Pf convention (the same compatible contact class as in the native \(Q^\dagger Q\) constructions). All such contacts below may depend on the original gauge field without changing the gauge measure. Let \(V\) be the actual ordered \(2k\)-row source, including the reflected rows with original spin/transport. Write \(S=V^\dagger V\), and take the compatible positive contact
\[
 B=\frac14\big(S+\Gamma S\Gamma+\mathcal J S\mathcal J^{-1}
                   +\Gamma\mathcal J S(\Gamma\mathcal J)^{-1}\big).
\]
Then \(B\succeq S/4\), has rank at most \(8k\), and \(\|B\|\le\|V\|^2\). It preserves site support if the rows have fixed finite support, since \(\Gamma\) and the real-adjoint antiunitary are sitewise. A marker need not be replaced by a state-independent basis frame.

## Exact leading coefficient on the true exceptional stratum

Set \(p_B(t)=\operatorname{Pf}(C(D+tB))\) in the original orientation. If the true \(K=\ker D\) has dimension \(2k\), let \(E\) be its orthonormal frame and \(B_{00}=E^\dagger B E\). The normal block decomposition \(D=0_K\oplus D_\perp\) gives
\[
 [t^{2k}]\det(D+tB)
   = \det(B_{00})\det D_\perp,\qquad
 [t^k]p_B(t)=|\det D_\perp|^{1/2}\det(B_{00})^{1/2}.             \tag{1}
\]
For the first equality, factor one \(t\) from each of the \(2k\) kernel rows and put \(t=0\) in the remaining block lower triangle. For the second use the Pf square and the nonnegative orientation. If \(B_{00}\) is singular, positivity of \(B\) implies a common null vector for \(D,B\), \(p_B\) is identically zero, and the right-hand side remains zero. If \(B_{00}>0\), \(D+tB\) is invertible for all real \(t>0\), since its real part is positive; the original nonnegative Pf orientation extends to it by adding \(sI\) and continuing \(s\downarrow0\). No inverse on \(K\) was introduced.

On this exact stratum, the original ordered raw source numerator satisfies
\[
 |{\cal F}(M,V)|
 =|\det D_\perp|^{1/2}|\det(VE)|
 \le 4^k[t^k]p_B(t).                                         \tag{2}
\]
The equality uses the true saturated pair expansion: all zero slots must be occupied and, since there are exactly \(2k\) legs, no regular pair is occupied. The comparison follows from \(B_{00}\succeq (VE)^\dagger(VE)/4\), including singular contractions. In particular it uses the magnitude of the original signed cofactor, not a substitution of its sign. If more than \(2k\) zero modes occur, both the raw source numerator and \([t^k]p_B(t)\) vanish exactly. If exactly paired chirality counts of rows and kernel do not agree the original cofactor is zero, independently of (2). Lower nonzero nullities with unsaturated regular pairs are not bounded by (2) as stated.

## Nonnegative ambient coefficients and monotone supports

All coefficients of \(p_B(t)\) are nonnegative. If there is a common kernel the polynomial is identically zero. Otherwise \(D+zB\) is invertible for \(\operatorname{Re}z>0\): a zero vector would annihilate the nonnegative real parts and hence lie in the common kernel by \(\Re D=D^\dag D\). Every Pf polynomial root therefore lies in the closed left half-plane. The polynomial is real in the compatible convention, and positive for real \(t>0\). Real linear factors \(t+a\) and conjugate quadratic factors \(t^2+2a t+a^2+b^2\) all have \(a\ge0\), and the leading constant is positive. This proves the sign claim without dividing by \(p_D\).

Likewise if \(E_1\succeq0\) is another compatible contact, the real polynomial \(\operatorname{Pf}(C(D+tB+sE_1))\) either is zero identically (a simultaneous common kernel) or has no zeros when both real parts are strictly positive, by the same energy argument. Its coefficients are nonnegative: for real \(s>0\) each univariate \(t\)-coefficient is nonnegative by the preceding factorization, and each \(t\)-coefficient, viewed as a polynomial in \(s\), is either identically zero or right-half-plane zero-free. For the latter claim, the leading \(t\)-coefficient is zero-free on \(\Re s>0\): it is a locally uniform limit of \(p(R,s)/R^d\) as real \(R\to+\infty\), where \(d\) is the actual \(t\)-degree, and it is not identically zero. Hurwitz therefore applies and the \(t\)-degree is constant on these slices. Apply Gauss–Lucas to the ensuing \(t\)-derivatives on each such slice, and evaluate at \(t=0\) as a locally uniform boundary limit from \(t>0\), using Hurwitz once more. This also applies to a polynomial independent of \(t\). Nonnegative on real \(s>0\) plus factorization yields all joint coefficients nonnegative. In particular replacing \(B\) by \(B+E_1\) increases each univariate coefficient. For a source with \(\|V\|\le L\) and literal support \(S_{\rm sites}\), one can monotonically upper bound by the auxiliary compatible local contact \(L^2 P_{S_{\rm sites}}\). This loses actual orientation information; the sharper detector remains \(B(U)\).

Denote the normalized auxiliary pressure coefficients by \(\mathcal P_{B,j}=Z^{-1}\int[t^j]p_B(t)\,d\mu_g\). Formula (2) thus implies the actual exceptional bound
\[
 Z^{-1}\int_{\dim\ker D=2k}|{\cal F}(M,V)|\,d\mu_g
 \le 4^k\mathcal P_{B,k}
 \le 4^k t^{-k}\left(\frac{\int p_B(t)\,d\mu_g}{Z}
                           -\sum_{j<k} t^j\mathcal P_{B,j}\right),\quad t>0.
\]
All terms are finite at fixed cutoff. In particular \(k=2\) gives a rooted positive second cofactor for the rank-four degree-four physical exceptional sector that the original massless probability never sees. This supplies an estimate target in the **original unshifted normalization**; no smallness of this actual marked pressure, no signed exceptional comparison, and no score are asserted.

Independent finite-field replay: 119,824 skew-compatibility, singular leading coefficient, common-kernel and raw determinant-square assertions. The real polynomial coefficient signs are proved analytically rather than inferred from finite-field arithmetic.

A derivative-free version uses only \(k+1\) exact positive virtual-contact pressures:
\[
 \mathcal P_{B,k}\le\frac{\Delta_t^k\mathcal P_B(0)}{k!t^k},\qquad
 \mathcal P_B(t)=Z^{-1}\int p_B(t)\,d\mu_g.
\]
Indeed the \(k\)th forward difference annihilates all lower degrees and gives \(k!\,{\textstyle\left\{\begin{smallmatrix}j\\k\end{smallmatrix}\right\}}\,t^j\) on \(t^j\), where the Stirling coefficient counts partitions into \(k\) nonempty groups. All remaining coefficients are nonnegative. At \(k=2\) the expression is \((\mathcal P_B(2t)-2\mathcal P_B(t)+1)/(2t^2)\). The test uses the same gauge weight and unshifted normalizer at every term.

For fixed finite Wilson-word rows based on actual contractible patches, the bound \(B(U)\preceq w(U)P_{S_{\rm sites}}\) can retain the field dependence \(w(U)\lesssim \sum_{p\in{\cal T}}\|1-U_p\|^2\) for their actual finite filling tubes and bounded fixed profiles. Coefficient monotonicity gives \([t^k]p_B(t)\le w(U)^k[t^k]p_{P_{S_{\rm sites}}}(t)\) at every field. This is a curvature moment against the **positive marked coefficient** measure, not the massless Pfaffian vacuum. Small average plaquette deficit in the latter alone does not bound it.
