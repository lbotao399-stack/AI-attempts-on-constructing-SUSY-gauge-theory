# Exact native adjacent-link Wilson heat bath with the complete absolute mark

## Claim and scope

Consider a block of unfrozen SU(2) links, conditional on the actual exterior, with a pivot and leaves. Each pivot–leaf pair shares exactly one Wilson plaquette, no two leaves occur together in any plaquette, and no plaquette contains three active links. Two distinct outgoing links at the same vertex on the four-dimensional torus are the basic two-link example, with five ordinary staples and one shared plaquette per link. No commutation or Cartan hypothesis is imposed. The conditional target is the original Wilson law times the unchanged positive reference \(A\), which can be the sum of the absolute values of all native Pfaffian and marked-source rows. This result gives an exact block heat bath and a bound on its *Wilson* rejection overhead, not a Pfaffian ratio bound or a whole-volume spectral gap.

## Eliminate the leaves exactly

Identify the links with unit quaternions \(x,y_i\in S^3\) and normalize Haar to probability. Write the Wilson exponent as
\[
 a\cdot x+\sum_i(b_i\cdot y_i+\beta x^{T}R_i y_i),\qquad R_i\in O(4).
\]
Left/right multiplication by frozen unit quaternions and conjugation are orthogonal. By cyclicity of the real part, even a genuinely noncommuting shared plaquette \(\operatorname{Re}(u x^\sigma v y_i^\tau w)\) has the indicated bilinear form, including either link inversion. Neither a separable approximation nor a copy of either shared plaquette is used.

The normalized one-link partition is
\[
 Z(s)=\int_{S^3}e^{\sqrt{s} y_0}dy=\sum_{k\ge0}\frac{s^k}{4^k k!(k+1)!}=\frac{2I_1(\sqrt{s})}{\sqrt{s}}.
\]
Put \(f=\log Z\), \(c_i=|b_i|^2+\beta^2,\ d_i=2\beta R_i b_i,\ s_i(x)=c_i+d_i\cdot x,\ m_i=(|b_i|-\beta)^2\). The pivot marginal is proportional to \(e^{a\cdot x+\sum_i f(s_i(x))}\); given the pivot, the leaves are independent vMF with vectors \(b_i+\beta R_i^Tx\).

By [DLMF 10.21.15](https://dlmf.nist.gov/10.21.E15), \(Z(s)=\prod_{k\ge1}(1+s/j_{1,k}^2)\); log differentiation gives
\[
 0\le -f''(s)=\sum_k(s+j_{1,k}^2)^{-2}\le f'(s)/s
 \le 1/(2s^{3/2})\qquad(s>0).
\]
The last step uses \(d\log Z(h^2)/dh=\mathbb E_h y_0\le 1\); also \(-f''(s)\le f'(0)^2=1/64\) for all \(s\ge0\). The Bessel sum at zero is bounded without a lower bound on the first zero.

## Tangent envelope and rejection cost

Let \(n\) maximize \(a\cdot x+\sum_i f(s_i(x))\) on the *closed unit ball*. For any \(x\) in that ball, \(\|f'(s_i(x))d_i\|\le \beta |b_i|/\sqrt{m_i}\) when \(m_i>0\). Another useful bound, independent of a small \(m_i\), comes from
\(\|f'(s_i(x))d_i\|=2\beta |b_i| f'(s_i(x))\le\beta |b_i|/4\).
If \(|a|>\sum_i\min(\beta |b_i|/\sqrt{m_i},\,\beta|b_i|/4)\), interpreting the first as \(+\infty\) at \(m_i=0\), the gradient is uniformly nonzero. Then \(n\in S^3\) and its gradient \(v=a+\sum_i f'(s_i(n))d_i=Hn,\ H>0\). This criterion is sufficient, not necessary. If the pivot and all \(R_i b_i\) already align in the same direction, take \(n\) to be that direction directly, irrespective of the criterion. If neither argument applies, any deterministic anchor \(n\in S^3\) still gives a valid tangent proposal with the exact accept ratio below; only the strong-staple cost bound needs \(v=Hn\).

For a deterministic anchor, draw \(x\) from vMF with vector \(v\). Accept with
\[
 R(x)=\exp\left\{\sum_i[f(s_i(x))-f(s_i(n))-f'(s_i(n))(s_i(x)-s_i(n))]\right\}\le1.
\]
Leaves can be drawn only after pivot acceptance. Each \(\operatorname{vMF}(h)\) draw itself has a simple rejection implementation: for \(|h|=H\ge1\), draw \(Y\sim\Gamma(3/2,H)\), accept with \(\sqrt{1-Y/2}\,\mathbf 1_{Y\le2}\), and draw the perpendicular direction uniformly on \(S^2\) at height \(1-Y\). Its acceptance is at least \(1-3/(4H)\), using \(\sqrt{1-y/2}\,\mathbf 1_{y\le2}\ge1-y/2\) with the left side set to zero past \(2\). For \(0\le H<1\) the direct Haar proposal with acceptance \(e^{h\cdot x-H}\) has rate at least \(e^{-2}\). Computable exp/Bessel comparisons may be refined by interval arithmetic until their independent uniform threshold is separated, almost surely. When \(v=Hn\), \(Y=1-n\cdot x\) is a \(\Gamma(3/2,H)\) variable reweighted by the decreasing function \((2-Y)^{1/2}{\bf1}_{[0,2]}(Y)\). Hence \(\mathbb EY\le3/(2H)\), \(\mathbb EY^2\le15/(4H^2)\). The perpendicular part of \(x\) has isotropic conditional direction on \(S^2\). For \(d_{i,\parallel}=d_i\cdot n,\ d_{i,\perp}=d_i-d_{i,\parallel}n\) this yields
\[
 \mathbb E_q(s_i(x)-s_i(n))^2\le
 \frac{|d_{i,\perp}|^2}{H}+\frac{15|d_{i,\parallel}|^2}{4H^2}.
\]
With \(C_i=\min(1/64,1/(2m_i^{3/2}))\), Taylor and Jensen imply
\[
 p_W=\mathbb E_q R\ge
 \exp\left[-\sum_i\frac{C_i}2
 \left(\frac{|d_{i,\perp}|^2}{H}+\frac{15|d_{i,\parallel}|^2}{4H^2}\right)\right].
\]
For an approximate anchor, compute \(t=v/|v|\). Decompose parallel/perpendicular relative to \(t\), and replace each displayed second-moment upper bound \(V_i\) by \((\sqrt{V_i}+|d_i\cdot(t-n)|)^2\); this is the \(L^2\) triangle inequality with the exact same tangent accept formula. In particular, no exact saddle solver is needed for correctness or to certify a useful cost.

For any fixed finite star with \(m_i\gtrsim\beta^2,\ |d_i|\lesssim\beta^2,\ H\gtrsim\beta\), this is a positive bound uniform in \(\beta\), even without alignment. On the actual neighboring pair with frozen identity exterior, \(|a|=|b|=5\beta,\ H\ge5\beta,\ m=16\beta^2,\ |d|=10\beta^2\), the perpendicular term vanishes; conservatively using \(H\ge4\beta\) gives \(p_W\ge \exp[-375/(4096\beta)]\). At prescribed \(N\ge36,\ \beta=4\log N>12\) this exceeds \(0.9923\) by \(e^{-u}\ge1-u\). This is a cost bound for drawing the genuine *coupled Wilson* fixture, not a physical Pfaffian acceptance rate.

## Arbitrary exterior for an adjacent pair: a uniform Wilson envelope

For one leaf there is a stronger route that removes the strong-staple assumption. If \(d=0\) the pivot is itself vMF and needs no tangent rejection. Otherwise write \(e=d/|d|,\ a=a_\parallel e+a_\perp,\ x=u e+\sqrt{1-u^2}\,\omega\), with \(\omega\in S^2\). Then the axial density on \((-1,1)\) is proportional to
\[
 p(u)=\sqrt{1-u^2}\ e^{a_\parallel u}
 Z(c+|d|u)\, Z_3(|a_\perp|^2(1-u^2)),\qquad
 Z_3(s)=\frac{\sinh\sqrt{s}}{\sqrt{s}}.
\]
This follows from S³ Haar disintegration and the normalized S² vMF partition. Both log partitions are nondecreasing and concave in squared field: for \(Z_3\) use the same Bessel product at order \(1/2\), or \(\sinh\sqrt{s}/\sqrt{s}=\prod_{k\ge1}(1+s/(\pi k)^2)\). Composition of an increasing concave function with \(1-u^2\) is concave. The Haar factor makes \(\log p\) strictly concave, with \(p\) vanishing at both endpoints. This includes the case of a combined staple that reaches zero at an endpoint.

Let \(m\) be its unique mode and \(\ell<m<r\) the points where \(p/p(m)=e^{-1}\). A normalized rejector uses the majorant of \(p/p(m)\) that is \(1\) on \([\ell,r]\), is \(\exp[(u-m)/(m-\ell)]\) to the left, and is \(\exp[-(u-m)/(r-m)]\) to the right. Draw from this piecewise law on the real line (two shifted exponential tails and a uniform middle), rejecting outside \((-1,1)\). Concavity proves the tail bounds by extrapolating the log chords. The same chords underbound \(\log(p/p(m))\) on \([\ell,m]\) and \([m,r]\). Therefore the majorant integrates to \((r-\ell)(1+e^{-1})\), while \(p/p(m)\) integrates to at least \((r-\ell)(1-e^{-1})\). The exact axial acceptance is at least \((e-1)/(e+1)>0.46\), uniformly over the entire exterior and all \(\beta\). The mode and crossings are uniquely determined computable reals using strict concavity, bracketing, and positive real series. Approximations may be used with rigorously rounded envelopes, or random decisions may be refined against the exact computable constants. Conditioned on \(u\), the angular law is S² vMF with field \(\sqrt{1-u^2}a_\perp\); draw its axis coordinate on \([-1,1]\) by inverting a one-dimensional exponential and its azimuth by a uniform angle. The leaf is then drawn by its original S³ conditional. Neither angular nor Wilson shared-link terms have been altered.

The subsequent absolute-mark rejection remains necessary. Thus there is a uniform bound of \((e+1)/(e-1)\) on axial proposals per exact Wilson draw for every actual exterior of the adjacent pair. There is no corresponding uniform bound here on the number of physical marked-polynomial evaluations per accepted draw; that is \(M/a_A\).
 
### Arbitrary exterior for a multi-leaf star when the shared-field span has rank at most two

Let \(L=\operatorname{span}(d_i)\) have rank \(q=1\) or \(2\). Project the pivot to \(z\in L,\ |z|\le1\), and split \(a=a_L+a_\perp\). The projected density for Lebesgue area/length is proportional to
\[
 (1-|z|^2)^{(2-q)/2}\exp(a_L\cdot z)
 \left[\prod_i Z(c_i+d_i\cdot z)\right]
 Z_{4-q}(|a_\perp|^2(1-|z|^2)),
\]
where \(Z_b(s)\) is the normalized S^{b-1} partition with squared field \(s\). For \(b=2,3\), the Bessel product at order \(b/2-1\) implies monotone log-concavity in \(s\). The entire projected density is log-concave, including with zeros beyond the ball, because \((2-q)/2\ge0\). At \(q=0\) use ordinary pivot vMF. The conditional unprojected pivot direction is vMF on \(S^{3-q}\), followed by the original leaf conditionals. Circle vMF needed at \(q=2\) can be drawn by one-dimensional angular inverse CDF (only the rank-\(q\) marginal rejection overhead is bounded below here).

For completeness, one can majorize this marginal without any staple scale condition. For a maximizer \(m\) define \(K=\{z:p(z)\ge p(m)e^{-1}\}-m\), and let \(\rho\) be its Minkowski gauge, infinite outside its generated cone. The envelope for \(p(m+y)/p(m)\) is \(1\) for \(y\in K\) and \(e^{-\rho(y)}\) outside. If a ray of the ball ends before it crosses the level, the outer envelope is still valid because the density is zero beyond that ray endpoint. Inside log concavity gives \(p/p(m)\ge e^{-\rho(y)}\). Since \(\{\rho\le t\}=tK\), the ratio of target to envelope integrals is at least
\[
 \frac{q\int_0^1t^{q-1}e^{-t}\,dt}{1+q\int_1^\infty t^{q-1}e^{-t}\,dt}.
\]
At \(q=1\) this is \((e-1)/(e+1)\); at \(q=2\) it is \((2e-4)/(e+4)>0.21\). To generate the envelope, draw \(W\) uniformly on \(K\), use its cone direction \(W/\rho(W)\), and independently draw the radius from the envelope radial density \(t^{q-1}({\bf1}_{[0,1]}(t)+e^{-t}{\bf1}_{(1,\infty)}(t))\). Direction is independent of \(\rho(W)\) by homothetic scaling even if \(m\) lies on the support boundary. For \(q=2\), one uniform \(K\) draw can itself use rectangular rejection in barycentric coordinates: if a triangle in \(K\) has at least half the maximum inscribed triangle area, any point of \(K\) has every barycentric coordinate in \([-2,2]\), since replacing the corresponding vertex gives triangle area equal to the absolute coordinate times the chosen area. Use the rectangle \([-2,2]^2\) for two independent barycentric coordinates; its area is 32 times the inscribed triangle area. Thus each rectangular attempt has rate at least \(1/32\) after that deterministic geometry is obtained. All these constants concern Wilson proposals, not the absolute-mark cost or complexity of computing the level-set geometry to a prescribed resolution. Rank three or four is not covered by this log-concavity argument.

## Restore the native absolute reference without cancellations

Take any finite valid pointwise envelope \(0\le A(X)\le M\) on the block, with \(a_A=\mathbb E_W A>0\). A crude existence envelope is the sum of weighted coefficient absolute values of the original real polynomial rows on the compact quaternion cube. Sharper interval certificates are compatible. After the exact coupled Wilson draw, accept with \(A(X)/M\); complete signed Pfaffian/cofactor polynomials are evaluated only in this stage. The accepted density is exactly \(W(X)A(X)/a_A\). Return the original signed observable \(F(X)/A(X)\) on the accepted support (assuming \(F=0\) wherever \(A=0\)), so \(\mathbb E_{WA/a_A}[F/A]=\mathbb E_W F/a_A\); do not replace \(A\) by a signed polynomial or a constant vacuum. Expected pivot candidates per accepted draw are \(M/(a_A p_W)\). Equivalently, try one pivot per update and hold on any rejection; with the exterior frozen the transition is \((1-\epsilon)I+\epsilon\Pi\), where \(\Pi\) refreshes the exact block and \(\epsilon=p_W a_A/M\). Its conditional contraction is \(1-\epsilon\). If initialized under the original full reference, or embedded as a conditional Gibbs kernel, the exact full exterior law is preserved. This argument neither generates the full exterior by itself nor bounds \(M/a_A\) there. All original row signs and source contacts remain whatever the supplied native code computes.

The deterministic companion checks the plaquette incidence and orthogonal frozen transforms, outward rational partition jets using positive-series tails, and exact finite conditional absolute-reference detailed balance with vanishing weights and signed readouts. It is deliberately not a replay of a physical \(N=36\) marked Pfaffian.
