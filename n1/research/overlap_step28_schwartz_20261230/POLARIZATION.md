# Finite momentum formula for the oriented Pfaffian

[Polar equations](POLAR.md) · [Antiperiodic grid](FERMIGRID.md) · [Construction](CONSTRUCTION.md)

`Screening.formula` in [APResponse](ChargeLimit/APResponse.lean)
evaluates the quadratic coefficient of the actual massless logarithm.
The period \(N\) and the four cuts are arbitrary. There is no
gauge-field average in this formula. For a general real tangent \(A\)
the inputs \(B,C\) are the coefficients of \(t,t^2\) in the literal
Wilson operator on `Tree.lift A`. The theorem
[`along`](ChargeLimit/APAlong.lean) supplies both inputs for a single
direction, arbitrary real site profile and third color.

The site transform in [APTransform](ChargeLimit/APTransform.lean)
is \(M\mapsto N^{-4}{\cal F}^\dagger M{\cal F}\), with one seam in
each coordinate. Write \(M_{pq}\) for its blocks, of dimension
\(4\cdot3=12\), and \(z_p=(e^{ip_i})_i\).
All sums use the full AP mesh, including the point \(\pi\) when
present. Write
\[
 m=-1+\sum_i(1-\cos p_i),\quad S=i\sum_i\gamma_i\sin p_i,\quad
 r=(m^2+\sum_i\sin^2 p_i)^{1/2}.
\]
Then \(H_p=\gamma_5(m+S), V_p=(m+S)/r, R_p=rI\).
The factor \(r\) is at least one.
The exact inverse block is \(g_p=I-S/(r+m)\) with \(r+m>0\) on
the AP grid. In all expressions with an implicit color factor
these spin matrices are tensored with the color identity.

For \(P=B_{pq}, Q=B_{qp}\), put \(J(P)=\gamma_5 P\).
Define the following matrices, with reversed arguments on \(X_{qp}\)
and \(F_{qp}\) understood.
\[
\begin{aligned}
 X_{pq}(P)&=(J(P)H_q+H_pJ(P))/(r_p+r_q),\\
 F_{pq}(P)&=(P-V_pX_{pq}(P))/(2r_q),\\
 Y_{pq}(P,Q)&=(J(P)J(Q)-X_{pq}(P)X_{qp}(Q))/(2r_p),\\
 G_{pq}(P,Q)&=(-2F_{pq}(P)X_{qp}(Q)-V_pY_{pq}(P,Q))/(2r_p).
\end{aligned}
\]
The logarithm has quadratic coefficient
\[
 \sum_p\left\{
 \tfrac12\operatorname{tr}(g_p F_{pp}(C_{pp}))+
 \sum_q\left[
 \tfrac12\operatorname{tr}(g_p G_{pq}(P,Q))-
 \tfrac14\operatorname{tr}(g_p F_{pq}(P)g_q F_{qp}(Q))
 \right]\right\}.
\]
The outer trace term is `oneHop` and the inner bracket is `twoHop`.
The calculation retains all colors and uses the Majorana half-log
exactly once. With \(T_3=-i\sigma_3/2\), the adjoint generator \(L\)
is real skew with \(\operatorname{tr} L^2=-2\). For profile \(a(x)\),
the forward shift is multiplied on the left by
\(I+t a L+t^2 a^2 L^2/2+o(t^2)\) at each site.
The reverse orientation follows by conjugate transpose.
