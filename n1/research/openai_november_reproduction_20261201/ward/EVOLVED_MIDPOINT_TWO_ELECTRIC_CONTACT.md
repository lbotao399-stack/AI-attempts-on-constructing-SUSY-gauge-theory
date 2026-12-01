# Joined electric contact in the actual evolved-current midpoint state

Use the original signed mass \(m\), kinetic factors \(K=\bigotimes_e K_e\),
and full Wilson–Majorana canonical multiplier \(A\), with
\(T=A^{1/2}KA^{1/2}\) on the Gauss-invariant Hilbert space. Keep
\(Z_N=\operatorname{Tr}_{\mathrm{phys}}T^N\).
Let \(B\) be any original evolved half-history containing the projected
native current, with all other dictated unmarked powers. Place an
**unmarked** kinetic step in its reflected arc, and suppose the
reflected history has the form
\[
 G=\frac{\operatorname{Tr}_{\mathrm{phys}} B^\dagger T B}{N^3Z_N}>0.
\]
There is no source collision at the midpoint. This prescription applies
directly to a reflection-symmetric current separation with the
appropriate odd-length empty arc; padding denotes actual empty
transfer steps, not extra time evolution inserted into a correlator.
A general nonreflected history is not treated as this probability.

For \(L=K^{1/2}A^{1/2}B\), write
\[
 p_\ell=\frac{\|P_{\ell,e}L\|_2^2}{\|L\|_2^2}
\]
using the kinetic charge projectors for one original link \(e\).
They commute with the Gauss projector, not necessarily with the
multiplier \(A\) or the source. This is an **exact physical** probability
of the original evolved current, because \(\|L\|_2^2=N^3Z_NG\).
Its normalization has not been replaced by a cut or free trace.
In particular the raw no-current density is not interchangeable with
\(p_\ell\). If \(G=0\), positivity gives \(L=0\), and one uses no ratio.

## Contact value, band error, and a useful sign localization

For the complete color-summed same-step kinetic mark, use the exact
relative multiplier from the companion kinetic spectrum proof,
\[
 R_\ell=-\ell(\ell-1)/\beta^2+3r_\ell/\beta,\qquad
 r_\ell=I_{\ell+2}(\beta)/I_{\ell+1}(\beta).
\]
With \(G_{w^2}\) the *same* history with the two-electric replacement at
this one kinetic midpoint, the exact relative bound reads
\[
 \frac{G_{w^2}}G=\mathbb E_p R_\ell,\qquad
 \frac{3\beta-M_2-6M_1}{\beta^2}
 \ \le\ \frac{G_{w^2}}G\ \le\ \frac{3\beta-M_2}{\beta^2},
 \tag{1}
\]
where \(M_2=\mathbb E_p[\ell(\ell-1)]\) and \(M_1=\mathbb E_p[\ell+2]\).
The equality is first valid with the kinetic spectral restriction
finite, then on removing it by absolute convergence: directly, the
central marked heat operator is bounded and trace class on a fixed
lattice, and \(|R_\ell|\lambda_\ell\) is summable with representation
multiplicity by the Bessel factorial tail. All other factors are
bounded at finite lattice and cutoff. No inverse Wilson spacetime
operator, mass derivative of the source, or extra Pfaffian
normalization appears.

For the inequalities use \(0<r_\ell<1\) and the positive continued
fraction
\[
 r_\ell=\big(2(\ell+2)/\beta+r_{\ell+1}\big)^{-1}
 >\big(1+2(\ell+2)/\beta\big)^{-1},
 \qquad 0<1-r_\ell<2(\ell+2)/\beta .
\]
Thus the required sign can depend on a **current-weighted** charge
moment, even near the natural \(\ell\) scale. If \(M_2<3\beta-6M_1\)
the contact is positive; if \(M_2\ge3\beta\) it is strictly negative.
Nothing here asserts that the actual current satisfies either
inequality. Both moment bounds can be replaced by an exact interval
via evaluating \(R_\ell\) up to an integer \(L_0\) and retaining the
tail \(\mathbb E_p[\ell(\ell-1)1_{\ell>L_0}]\) and \(p(\ell>L_0)\);
the total unknown tail lies in
\[
 [-\beta^{-2}\mathbb E_p(\ell(\ell-1)1_{\ell>L_0}),
  \ 3\beta^{-1}p(\ell>L_0)
       -\beta^{-2}\mathbb E_p(\ell(\ell-1)1_{\ell>L_0})].
\]
A physical test of \(p\) uses an inserted bounded \(e^{-hC_e}\) between
the same two heat half-factors, leaving both \(Z_N\) and every other
step unchanged. Then its response relative to \(G\) is
\(\sum_\ell p_\ell e^{-h\ell(\ell+2)/4}\), i.e. a positive Laplace
transform in the current-weighted kinetic representation. This is
a way to certify charge tails from actual marked calculations,
not an auxiliary positive gauge law. In particular the unmarked
thermal Casimir bound on \(Z_N\) alone does not bound \(M_1,M_2\) in
(1).

## One midpoint answer does not control a squared leakage

If one tried to absorb just this scalar kinetic contribution by a
constant multiple \(\mu\) of its same history, the strong relative
square is exactly
\[
 \frac{\|(R_e+\mu)L\|_2^2}{\|L\|_2^2}
 =\operatorname{Var}_p(R)+(\mu+\mathbb E_pR)^2.
 \tag{2}
\]
For two admitted reflected histories \((G_i,p^{(i)})\) and one common
real \(\mu\), the infimum of the sum divided by \(G_1+G_2\) is
\[
 \theta\,\operatorname{Var}_{p^{(1)}}(R)
 +(1-\theta)\operatorname{Var}_{p^{(2)}}(R)
 +\theta(1-\theta)(\mathbb E_{p^{(1)}}R-\mathbb E_{p^{(2)}}R)^2,
 \qquad \theta=G_1/(G_1+G_2).
\]
Each \(G_i\) uses the same \(Z_N\), original mass, and original shifted
powers. This is a precise difference between a Ward mean and a
current-relative norm: cancellation of the mean need not suppress
the spin spread or the difference of the two histories.

For example, *if* one reflected current history puts limiting
positive probabilities in two disjoint compact intervals in
\(\ell/\sqrt\beta\) with separated squares, then
\(\operatorname{Var}_p(R)\) has a strict \(\Omega(\beta^{-2})\)
lower bound. On bounded intervals the Gaussian asymptotic for
\(\beta R_\ell\) is uniform (sequential compactness and the common
dominated-convergence bound); use
\(\operatorname{Var}(R)=\tfrac12\mathbb E[(R-R')^2]\) in the two
opposite ordered blocks. This is conditional, not a proved kinetic
law for the actual evolved current.

The physical mass term \(m\chi\) in the complete source defect is
not literally this scalar midpoint counterterm. Other temporal
steps, noncentral pieces, the two-electric interference and all
clover contacts act on different locations in the same actual
history and may cancel (2). These formulas give an interpretable
supplier or obstruction **for the reflected scalar subproblem**,
not an \(N^{-2}\) bound or lower bound for the full \(m\chi+L+K\)
defect. A proof for that defect must preserve its ordered common
mass and normalization. No score change.
