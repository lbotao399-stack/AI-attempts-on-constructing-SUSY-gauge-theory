# The signed cross contrast at the heavy endpoint

Use the exact [electric–magnetic clock contrast](WARD_ELECTRIC_MAGNETIC_CLOCK_CONTRAST.md) with the native current \(\chi=E+B\), physical clock \(t=N/3\), and the original \(N^3 Z_N\) normalization. Fold strictly unequal ordered pairs, with larger thermal weight in the dominant orientation; coherent reversal flips both the centered derivative sign and \(\gamma_0\) spin. Write \(s=\pm1\), \(\omega>0\) and \(z=\tanh((N/2-t)\omega)\). For a source \(Y=E,B\), \(dI^Y_s=\sinh\omega\,d\nu^Y_s\) includes the sum of both thermal arc weights, and \(J^Y_s=\int z\,dI^Y_s\). Let \(dX_s\) be \(2\operatorname{Re}(E_s,B_s)\) with the same \(I\)-weight. It is a real signed measure. Equal-gap terms vanish from these derivative moments.

Define the native diagonal contrast variables
\[
 a=I^E_+-I^E_-,\quad b=I^B_+-I^B_-,\quad
 e=J^E_++J^E_-,\quad m_B=J^B_++J^B_- ,
 \qquad D=a m_B-b e .
\]
Set \(x=\sum_s\int z\,dX_s\), \(y=-\sum_s s\int dX_s\). The full reader slopes in the clock contrast are \(G=e+m_B+x\), \(A=-a-b+y\), whereas the diagonal clock differences have derivatives \(b-a\) and \(m_B-e\). Consequently
\[
 \frac{P}{Z_N^2}=-D+\frac12\sum_{s=\pm1}\int k_s(z)\,dX_s,\qquad
 k_s(z)=(b-a)z-s(m_B-e).
\]
This retains the exact signs of the coherent opposite arc and cancels every E-only and B-only product, even with arbitrary wrong-spin intensities. In particular the adverse cross part is the one affine kernel \(k_s\) in each spin, not the separate absolute deviations of both full readers. Its integrals use the original two marked clock combinations \(x,y\); a new nonlocal filter is not needed for the exact test. An independent exact check of the reduction used 4,000 signed complex-amplitude, six-label fixtures with rational \(z\).

## A sharp diagonal-data bound and a finite-moment option

Let \(p_s,q_s\) be densities of \(dI^E_s,dI^B_s\) in a common folded label measure. Pointwise Cauchy–Schwarz gives \(|dX_s/d\mu|\le2\sqrt{p_s q_s}\). With only those diagonals fixed, the maximum over unrestricted coherent amplitudes is
\[
 -D+\sum_s\int |k_s(z)|\sqrt{p_s q_s}\,d\mu .
\]
Indeed one can align the two amplitudes at each label with relative sign \(\operatorname{sign}k_s(z)\), then define its coherent reversed partner; this is a mathematical envelope, not an assertion of realizable independent phases for the physical Wilson operators. The one-sided bound is valid without that freedom. The affine chord bound
\[
 |k_s(z)|\le |k_s(0)|(1-z)+|k_s(1)|z
\]
gives a sufficient sign certificate involving only branch-resolved positive moments:
\[
 D > \sum_s\sqrt{W_s^E W_s^B},\qquad
 W_s^Y=|k_s(0)|(I_s^Y-J_s^Y)+|k_s(1)|J_s^Y .
\]
When a signed estimate is available, retain its sign and apply such an envelope only to the unresolved part of the integral. Neither this test nor its optimal diagonal envelope has yet been supplied on the native gauge ensemble.

### Optimal bound from the same first moments

In each spin put \(r_{s0}=\sqrt{(I_s^E-J_s^E)(I_s^B-J_s^B)}\) and \(r_{s1}=\sqrt{J_s^E J_s^B}\). The sharper sufficient test is
\[
 D>\sum_s\bigl(|k_s(0)|r_{s0}+|k_s(1)|r_{s1}\bigr).
\]
Indeed set \(c_{s0}=\tfrac12\int(1-z)dX_s\) and \(c_{s1}=\tfrac12\int z\,dX_s\). Integrating the positive two-source Gram matrix separately against \(1-z\) and \(z\) gives \(|c_{si}|\le r_{si}\). The contribution to \(P/Z_N^2+D\) is exactly \(\sum_{s,i}k_s(i)c_{si}\). Per spin, the old squared radius minus the new squared radius is
\[
 |k_s(0)k_s(1)|\!
 \left[\sqrt{(I_s^E-J_s^E)J_s^B}-\sqrt{J_s^E(I_s^B-J_s^B)}\right]^2 .
\]
Thus the gain comes from different electric and magnetic mean gaps, and uses no new moment.

The box is exact for the abstract relaxation on \([0,1]\): take a positive Gram atom at each endpoint with its corresponding diagonal masses and real cross entry \(c_{si}\). For positive diagonals with \(0<J_s^Y<I_s^Y\), moving the two atoms to \(\eta,1-\eta\) realizes every strictly interior cross pair exactly for small enough \(\eta>0\). In fact if \(M_0,M_1\) are the two desired integrated Gram matrices, the replacement masses are \(((1-\eta)M_0-\eta M_1)/(1-2\eta)\) and \(((1-\eta)M_1-\eta M_0)/(1-2\eta)\). Strict positivity of \(M_0,M_1\) gives positive replacements. In particular the uncut box optimum is the supremum on \(0<z<1\), by first moving the cross pair into the interior. The same sharpness statement holds for a slope-constrained box with a feasible strict-interior cross point, by mixing towards that point before moving the atoms. This argument does not assert that such Gram atoms are Wilson source amplitudes.

If one full reader is already enclosed, intersect the box with its interval for \(x=2\sum_s c_{s1}\) or \(y=-2\sum_{s,i}s\,c_{si}\). This needs no additional spectral filter. The upper bound has a simple exact evaluation at a prescribed slope: optimize the variables absent from that equality independently; absorb each sign in the equality into its variable so it becomes \(\sum_i u_i=T\) with \(|u_i|\le r_i\). Starting at \(-r_i\), allocate the remaining displacement \(T+\sum_i r_i\) in decreasing order of the transformed objective coefficients, at most \(2r_i\) per variable. Exchanging any positive allocation from a lower to a higher available coefficient proves optimality. Feasibility is \(|T|\le\sum_i r_i\). For a slope interval, check its clipped endpoints and the intervening breakpoints of this piecewise-affine optimum, or use the unconstrained optimum if its slope is admissible. If both slopes are known exactly, the cross contribution is already fixed by the contrast identity. This folded test still needs the original ensemble's diagonal moments; the determinant orientation is a separate check.

## Why separate spin purity is not enough

At one fixed folded gap let the \(I\)-normalized real amplitudes be \(E_+=1,E_-=\varepsilon,B_+=0,B_-=-\varepsilon^2\), \(0<\varepsilon<1\), and take both thermal arcs in the same coherent convention. Then \(a=1-\varepsilon^2,\ b=-\varepsilon^4,\ e=z(1+\varepsilon^2),\ m_B=z\varepsilon^4\); thus \(D=2z\varepsilon^4\). Here \(X_-=-2\varepsilon^3\) and \(k_-(z)=-2z\), so \(P/Z_N^2=2z\varepsilon^3(1-\varepsilon)>0\). Changing only \(B_-\) to \(+\varepsilon^2\) keeps all separate source diagonals and all their clock moments unchanged but gives \(P/Z_N^2=-2z\varepsilon^3(1+\varepsilon)<0\). Both full-current spin sectors are nonzero and this example has coherence at a strictly nonzero gap. Thus near-purity relative to each component's own norm does not determine the sign when the minority scale is smaller. This is a finite folded transfer comparator, not a counterexample in the actual Wilson ensemble. No score credit.

[Exact replay](check_heavy_signed_cross_contrast.mjs): 4,096 diagonal spectra, 65,536 phase corners, and 512 one-gap purity signs.
