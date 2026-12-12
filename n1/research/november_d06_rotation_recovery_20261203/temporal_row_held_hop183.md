# R183: the actual E14 temporal row does not telescope at a fixed field

D06 Issue #300 / PR #303; original Wilson–Majorana, Renko6626,
native ChatGPT Astra. Parent 3ab72e1874db02ccf968e322aa830ee76d2f4dc8;
main 9cc248044e78044d4f25d7c2b365d0b67b80a875.
Original [E14 Eq. (4), Wilson §9][e14], blob
c0622959cf28b586e86b71bf18abdea4ca146998. Use
[R176](e14_soft_clover176.md), [R178](e14_covariant_hodge178.md),
[R179](hodge_lie_residual179.md) and [R181](first_moment_signed_ibp181.md).
This is a fieldwise obstruction to a specific shortcut, not a
counterexample to the signed Wilson angular theorem.

## 1. The output is the mu hop; exact transfer of the derivative to the held coefficient

In E14 the index \(\nu\) selects displacement and \(\mu\) the
actual **output hopping link**. Eq. (4) acts on \(U_{x\mu}\);
R176 uses \(T=T_\mu\) in \((YT)T^*\), and the Wilson-specific
improved stress also uses \(X_{(x,\mu),\cdots}D_W\).
The input plane force in R177/R178 is on the \(\nu\) link.
These two indices must not be identified. In particular the
actual \(Y_e E_g\) for the selected output uses \(F^g_\mu\),
as the R180 checker does, not \(F^g_\nu\).

Fix \(\mu=0\) and a spatial column. Let
\[
 C=(I+T_\nu^*)R_M(W_{\rm br})_{\nu0},\quad
 Q_0=2-T_0-T_0^*,\quad V_{x0}=-(\epsilon_x/2)(Q_0 C)_x .
\]
Here all \(T_j\) on Lie coefficients are genuine periodic
parallel transports at the root; \(Y_e H\) inside the original
trace still uses both AP Wilson spin hoppings and their true signs.
At fixed field the exact \(H^3\) trace test equals
\(8\langle V_e,\widehat F_e\rangle\) with
\(\widehat F_e=\sum_{p\ni e}(\operatorname{Tr}_f Q_p/2)F^g_{e;p}\),
by the original four-hop trace identity and the adjoint trace
square, including the true higher-order force correction. For
an arbitrary actual test (profile, scalar readers and/or cofactor)
write \(B\) for the resulting equivariant rooted Lie dual:
its color trace is still tested at the output link.

Let \(\tau\) be the rigid scalar time shift on the column,
\(q=2-\tau-\tau^{-1}\), \(D_+=T_0-I,\ D_-=T_0^*-I\).
Since parallel transport preserves the fiber pairing,
\[
 q\langle C,B\rangle_x
 =\langle Q_0 C,B\rangle_x+\langle C,Q_0 B\rangle_x
     -\langle D_+C,D_+B\rangle_x-\langle D_-C,D_-B\rangle_x .        \tag{4}
\]
This identifies the held coefficient terms exactly. If \(B=sG\)
with \(s\) a scalar test or profile, then
\(Q_0(sG)=s Q_0G-(\tau s-s)T_0 G-(\tau^{-1}s-s)T_0^*G\)
pointwise. The sum of the first term on the left of (4)
vanishes on the periodic column, but the sum of the original
row equals \(\sum_x\langle D_+ C,D_+ B\rangle_x
=\sum_x\langle C,Q_0 B\rangle_x\), not zero in general.
This follows from actual unitarity of the transported column,
not from moving an untransported Lie vector between roots.
The fixed-field test derivatives of \(s\) in this formula are
not the two Haar motion contacts \(Y_eF_i\) of R181; those
remain separately in that signed identity.

## 2. Exact nonzero leading coefficient for the genuine temporal-hop piece

Take any period \(N\ge6\). In each \(x_3\) slice put only
\(U_i(0)=q_{a_i}(2t)\), \(i=0,1,2\), with the three quaternion
axes \(a_i\), \(q_a(s)=(1-s^2+2sa)/(1+s^2)\), all other links
trivial and \(U_3=I\). Use the original periodic gauge/temporal
AP spin convention, \(R_M=I\) as the fixed constant-polynomial
read, \(\nu=1,\mu=0,\epsilon\equiv1\). On the column through
the spatial origin, the exact leading coefficients in the
quaternion imaginary axes are as follows (all other rows zero):
\[
\begin{array}{c|r|r|r}
 x_0 & (-2 Q_0 C)_{[t^2]} & F^g_{0,[t]} & \mathrm{dot}\\ \hline
 0   &(-24,0,-32)&(4,-1,-1)&-64\\
 1   &(8,0,16)&(0,0,0)&0\\
 N-2 &(-8,0,0)&(0,0,0)&0\\
 N-1 &(24,0,16)&(0,1,1)&16
\end{array}
\]
The tested sum of the dot column is \(-48\). For the original
color form \(-2\operatorname{Tr}\), the factor 4 in quaternion
axes and the profile factor 1/4 cancel. Thus the coefficient
of \(t^3\) of the **original** first temporal-hop \(H^3\)
trace summed on this column is \(8(-48)=-384\). The four-hop
words do not wind and carry no spurious seam sign. Extending
to the full spacetime sum, the only other nonzero column
per copy in \(x_3\) is at \(x_1=0,x_2=1\) with dot sum 16;
the dot sum is therefore \(-32\) per \(x_3\) copy and the
actual \(t^3\) coefficient is \(8(-32)\) per copy.
These are statements for the selected \(\mu=0\) row, not a
sum over all \(\mu\) and other R178 pieces.

To compute the coefficients, first use the true rational
quaternion links through degree three. Compute their ordered
rooted plaquette and both genuine transports in R179, then
use the bracket cube and mixed-hop split of W_br. The
closed-word \(H^3\) trace coefficient uses the actual
\(\widehat F_0\) above. The accompanying code checks the
transported result as a finite polynomial jet, not an
unverified continuum approximation. Since the exact variables
are analytic in \(t\) near zero, a nonzero coefficient is a
genuine pointwise obstruction. For the exact \(R_\rho\), the
third-order coefficient on a finite torus is rational in
\(\rho>0\), and multiplying by \(\rho\) as \(\rho\to\infty\)
recovers the nonzero identity-read coefficient. Thus generic
\(\rho>0\) (also generic in \(0<\rho\le1\)) gives nonidentity.
No lower bound for a prescribed \(\rho\) or a long-wave sine
profile follows. At any fixed volume the three-link field
can be arbitrarily weak.

This excludes identifying the bare pointwise \(\mu=0\) marked
trace with a literal periodic rigid time difference, even
though its gauge row contains \(Q_0\). It does not exclude a
true signed transfer coboundary after cancellations, including
the two contacts and differentiated Pfaffian, or a spectral
input for the actual tested mixed expectation. The arbitrary
signed near-zero band in the [projected result](projected_signed_high_band183.md)
is not thereby bounded from below.

[e14]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9cc248044e78044d4f25d7c2b365d0b67b80a875/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md
