# X4: certify a physical odd band with three native AP clocks

This is a finite-volume test on the original positive AP transfer, not an approximation to the actual critical mass or an extrapolation from fixed-field data. Use a finite family of complete gauge-invariant odd test insertions in the same native clock and normalization. For a Hermitian insertion \(O\) (or for the symmetric two-orientation correlation of a general \(F,F^\dagger\)), write
\[
 G(r)=\tfrac12[C(N/2-r)+C(N/2+r)]
     =\int \cosh(r\omega)\,dM(\omega)
\]
with \(dM\) the positive folded midpoint Gram and \(\omega\) the nonnegative absolute transfer gap in lattice-time units. The polarization across an operator family gives a matrix-valued positive measure. Both AP thermal orientations and the true \(Z_N\) are included in \(M\). No positivity of the unintegrated Pfaffian is used.

Choose a positive integer stride \(q\asymp N/12\), odd when \(N\) is odd, small enough that the following clocks sit strictly inside the original AP arcs. Let \(G_j=G(jq)\) for even \(N\), and \(G_j=G((j+1/2)q)\) for odd \(N\), \(j=0,1,2\). All readings are at **original integer lattice sites**, including for odd \(N\). Set \(x=\cosh(q\omega)-1\ge0\) and push the measure to \(x\), using \(dS=dM\) on even periods or \(dS=\cosh(q\omega/2)dM\) on odd. For even periods \(G_j\) integrates the Chebyshev polynomial \(T_j(1+x)\) against \(S\). For odd periods use \(\cosh((j+1/2)q\omega)/\cosh(q\omega/2)\); its first three polynomials are \(1,1+2x,1+6x+4x^2\). The exact degree-two moments are therefore
\[
 M_0=G_0,\quad
 (M_1,M_2)=
 \begin{cases}
 (G_1-G_0,(G_2-4G_1+3G_0)/2), & N\text{ even},\\
 ((G_1-G_0)/2,(G_2-3G_1+2G_0)/4), & N\text{ odd}.
 \end{cases}
\]

For a target band \(\omega<\ell/N\), choose \(u=\cosh(q\ell/N)-1>0\). For any scalar \(a<u\) the two explicit certificate matrices are
\[
 S([0,u))\succeq M_0-\frac{M_1}{u},\qquad
 S([0,u))\succeq M_0-\frac{M_2-2aM_1+a^2 M_0}{(u-a)^2}.
\]
The pointwise upper bounds on \(1_{[u,\infty)}(x)\) are \(x/u\) and \((x-a)^2/(u-a)^2\); the low interval is open at \(u\), so atoms on the band edge are handled conservatively. Outward intervals for the three actual native reads can be propagated through either expression, fixing rational \(a\) and using a rational lower bound for \(u\) if useful. On the support of \(M_0\), a generalized eigenvector of \(M_1\) or of the squared expression relative to \(M_0\) identifies the strongest test direction for that selected certificate. An absolute positive value is needed for a nonzero norm; a large fraction of a vanishing \(M_0\) does not score.

## Sharp scalar bound given these data

For a fixed direction of positive \(M_0\), write \(\mu=M_1/M_0\), \(v=M_2/M_0-\mu^2\). If \(\mu<u\), the sharp abstract upper bound on the high-band mass fraction from these moments is
\[
 \min\left(\frac{\mu}{u},\ \frac{v}{v+(u-\mu)^2}\right).
\]
The second bound minimizes the square test over \(a<u\), with optimizer \(a=\mu-v/(u-\mu)\). If \(v\le\mu(u-\mu)\) then \(a\ge0\) and masses at \(a,u\) realize the second bound (the zero variance case is a single atom). Otherwise put masses \(p_R=(\mu^2+v-\mu u)/(R(R-u))\) at \(R\), \(p_u=(\mu R-\mu^2-v)/(u(R-u))\) at \(u\), and the balance at zero, with \(R\) sufficiently large. They match the moments and converge in high mass to \(\mu/u\). When \(\mu\ge u\) no positive uniform low-band lower bound follows: for \(\mu>u\) use two atoms at and above \(u\); at \(\mu=u,v>0\) the just-described \(0,u,R\) sequence gives high mass tending to one; \(v=0\) is trivial. This is exact only for the scalar abstract moment relaxation, not an assumption about Wilson transfer eigenstates or realization of all tested directions by the same spectrum.

## What a positive certificate gives physically

The projected original zero-clock Gram on \(\omega<\ell/N\) dominates the certified mass, since \(\cosh(N\omega/2)\) dominates its original midpoint reweight factor (either \(1\) or \(\cosh(q\omega/2)\)). At the actual clock \(t=N/3\), the weight is \(\cosh(N\omega/6)\); it too dominates both factors by the choice \(q\asymp N/12\). Thus a strictly positive uniform low-band certificate gives both the original odd separated signal and a band mass for the transfer-defined energy regularization without inventing a gap scale. If physical spacing is \(a_N\), the certified physical band is \(\ell/(Na_N)\); to infer bounded projected physical energies along a sequence one must keep this scale bounded (or choose the cutoff threshold from a fixed physical \(E\)). The same formula works for any \(u=\cosh(q a_N E)-1\). If applying an even real smooth transfer-time convolution with \(|\widehat\chi|\) bounded below by \(c_\chi\) on this physical band, at least \(c_\chi^2\) of its mass is retained.

On the strict angular strip where original odd screening holds, \(G_0\) itself tends to zero faster than every inverse power along such macroscopic midpoint clocks, so optimizing cannot falsely produce a signal there. This test is directed at the real tracked, potentially outside-strip critical trajectory. No original critical clock values or continuum gate closure are asserted.

Adjacent exact replay covers 1,536 rational parity and positive-tail tests.
