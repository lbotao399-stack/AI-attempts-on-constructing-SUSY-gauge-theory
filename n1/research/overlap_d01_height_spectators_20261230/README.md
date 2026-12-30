# Complex height tests on the original two-row word

[Lean entry](SeaSpectator/Result.lean) · [Duality](SeaSpectator/Dual.lean) · [Equality and stability](SeaSpectator/Rotation.lean) · [Reproduction](REPLAY.md) · [Path estimates](../overlap_d01_joint_widths_20261230/README.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this adjoint overlap D01.2 construction result on 30 December 2026. Import `SeaSpectator.Result` and open `XuGap.SeaSpectator`.

## Result for one measured pair

Take a positive residual stage and two [controlled rows](../overlap_d01_joint_widths_20261230/SeaWidths/Bounded.lean) $f,w$. They are Borel functions of the same gauge field $U$, with finite bounds on the active configurations. Let $S(U)$ be the finite set of distinct heights, retaining the entire eigenspace at a repeated height. For $c\in S(U)$ write $a(U,c)$ for the gauge density times the original [ordered projected two-row word](../overlap_d01_projected_sea_rows_20261230/SeaRows/Original.lean). In particular the projection acts at the first slot before reduction. The [coefficient identity](SeaSpectator/Price.lean) gives $a=-\mathrm{sea}\cdot\mathrm{piece}$, including the minus sign. No pointwise division by a vacuum word is used.

For a Borel function $q(U,c)$ on the product of field and height, define

$$
F(q)=\frac{1}{\Re Z}\int\sum_{c\in S(U)}q(U,c)a(U,c)\,dU,\qquad
V=\frac{1}{\Re Z}\int\sum_{c\in S(U)}|a(U,c)|\,dU.
$$

Here $dU$ is the original link measure, and $\Re Z>0$ is the original common normalization. The second number is exactly `SeaRows.readTV s f w`. Each of the following assertions is formalized.

* If $|q|\le M$ on active configurations and their occurring heights then the [observed sum is integrable](SeaSpectator/Domination.lean) and $|F(q)|\le MV$. This does not require a bound at inactive configurations or unused heights.
* [greatest](SeaSpectator/Dual.lean) gives $V=\max_{|q|\le1}|F(q)|$. A single jointly Borel function $q_*$ realizes the maximum with $F(q_*)=V$. [signed_iff](SeaSpectator/Criterion.lean) gives the exact equivalence between a bound on $mV^2$ and that bound on $m|F(q)|^2$ for all the tests. In particular
$$
 m|F(q)|^2\le -\Re\operatorname{physical}(f,f)\,\operatorname{second}(w)
 \qquad (|q|\le1).
$$
* [radial](SeaSpectator/Rotation.lean) gives an exact error identity. Write $\phi(z)=|z|/z$ for $z\ne0$ and $\phi(0)=1$, and put $r=\phi(F(q))q$. For a contraction $q$,
$$
 2(V-|F(q)|)=\frac1{\Re Z}\int\sum_{c\in S(U)} |a(U,c)|
       \bigl(|r(U,c)-q_*(U,c)|^2+1-|r(U,c)|^2\bigr)\,dU .
$$
  Both terms in parentheses are nonnegative on the charged support. Thus equality holds exactly when one global phase aligns $q$ with $q_*$ for almost every field, simultaneously for every height with nonzero coefficient. The proof also covers $V=0$. For recovery of the real part, [stability](SeaSpectator/Stability.lean) uses $q$ itself in place of $r$.

## Why the maximizing phase is measurable

Measurable dependence of a single unweighted sum would not ensure measurable dependence of its separate terms. We first show that all strict half-lines can be observed.

For $b>0$ start at $x=(b^2-c^2)/(1+b^2)$ and iterate $x\mapsto x(3-x^2)/2$. On the active support $0\le c\le1$. The iterates approach $1,0,-1$ according to the sign of the starting point. Composing with $x(x+1)/2$ produces the [strict threshold](SeaSpectator/Threshold.lean) $\mathbf 1_{c<b}$ including the correct boundary value. For $b\le0$ the test is zero. At every finite iteration the test is [polynomial in the energy](SeaSpectator/Polynomial.lean). The local operator representation proves continuity on the active region for fixed rows. Off that region the priced coefficients vanish. [Observe](SeaSpectator/Observe.lean) then allows both row slots to be Borel and takes the pointwise limit at each field.

For an arbitrary measurable space $X$, suppose the constant and all strict half-line readings of a varying finite complex sum are measurable. [Rectangles](SeaSpectator/Rectangles.lean) applies the pi-system argument to measurable rectangles with a height half-line. [Joint](SeaSpectator/Joint.lean) takes simple function limits to cover every complex Borel multiplier. This step concerns measurability only. There is no exchange of an unbounded limit with a field integral.

Now take $X$ to be pairs $(U,t)$, pull the packet back by projection onto $U$, and test the diagonal $c=t$. The resulting [Borel coefficient](SeaSpectator/Diagonal.lean) equals $a(U,t)$ for an occurring height and zero elsewhere. Its phase $\phi$ is the required $q_*$. This argument makes no measurable choice of eigenvectors and places no separation condition on the heights.

## Application and boundary

Under the unchanged hypotheses of [paths_with_local](../overlap_d01_joint_widths_20261230/SeaWidths/Application.lean), let $u$ be the assembled path row plus the local row. Let $J$ be the tag set, $W$ the squared weight budget, $Q$ the common prefactor bound and $D$ the local price constant. With spacing $a$ and second-row bound $H$, [paths_with_spectator](SeaSpectator/Result.lean) gives

$$
 |F_{u,w}(q)|\le MH\sqrt{\frac{(\sqrt{W\,|J|Q}+\sqrt D)^2
                       \operatorname{rate}(a)}{m}} .
$$

This implements the bounded spectator step for a single measured pair in [Paths §1](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) and [Source (4)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). The multiplier acts after the signed price has been obtained. The result supplies no cancellation for an arbitrary multiplier inserted into that price. Physical path and local estimates, independent retained variables, higher matchings, incident contacts and strictly zero sea mass remain separate questions. The result carries no scoring claim.
