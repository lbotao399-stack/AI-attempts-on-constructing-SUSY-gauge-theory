# Independent AI review of bare Pfaffian inverse moments on a link patch

OpenAI Codex, Wilson review agent. On an even thermal lattice fix the links outside a patch of $r$ physical bonds. Let $P$ be the bare Wilson–Majorana Pfaffian divided by the fixed fine charge Pfaffian and $M=\max|P|$ on that patch. Assume $M>0$. For product probability Haar on the $r$ bonds and $0<s<1/4$, a strengthening of the proposed estimate is
$$
\int (M/|P|)^s\,dU\le
\left[\frac{\Gamma((1-4s)/2)}{\sqrt\pi\,\Gamma(2-2s)}\right]^r .
$$
The constant is independent of the exterior, lattice size and mass.

### Angular degree

Fix all other variables. As a single link traverses any translated one-parameter rotation of angle $t$ around a fixed color axis, its adjoint matrix has the form $A(E_0+wE_++w^{-1}E_-)B$ with $w=e^{it}$, $A,B$ fixed orthogonal and $E_0,E_+,E_-$ the complex rank-one projections onto the axis and its two circular polarizations. In each varying forward hopping block the coefficient of $w$ has rank at most two, from a rank-two Wilson spin projector and a rank-one color map. Its reverse block has the same rank bound. The total $w$ coefficient of $D_W$ has rank at most four, as does the $w^{-1}$ coefficient. Seam signs and other parallel links on the two-site torus preserve the bounds.

In the multilinear column expansion of $\det D_W$ no term can use more than four columns from the positive-frequency coefficient, or more than four from the negative-frequency coefficient. Its Laurent exponents therefore lie in $[-4,4]$. The charge-normalized Pfaffian is itself a Laurent polynomial by its defining alternating expansion. It obeys $P^2=\det D_W$ exactly. Squaring a nonzero Laurent polynomial doubles each extreme exponent, so those of $P$ lie in $[-2,2]$. This argument requires no inversion and the same bandwidth holds for zero restrictions.

### One-link Haar integral

Translate the maximizing tuple of links to the identity using Haar invariance. Write a unit quaternion as $(\cos(t/2),\,n\sin(t/2))$ with $n$ uniform on $S^2$. The angle has probability density $(1-\cos t)dt/(2\pi)$ on $[0,2\pi]$. Quaternion Haar pushes forward to rotation Haar, and an adjoint Pfaffian is unchanged by reversing the lift of any one link. For each fixed axis $n$ there is one angular polynomial to estimate.

On such a circle, multiply the Laurent polynomial by $w^2$ to obtain an ordinary polynomial of degree $d\le4$. For any root $a e^{i\phi}$ with $a\ge0$,
$$
|e^{it}-a e^{i\phi}|^2-(1+a)^2\sin^2((t-\phi)/2)
=(1-a)^2\cos^2((t-\phi)/2).
$$
The numerator root factor at $t=0$ has modulus at most $1+a$. Applying Hölder with exponent $d$ to all root factors reduces the normalized inverse moment to the supremum of the following scalar integral at $b=ds<1$:
$$
\int_0^{2\pi}\frac{(1-\cos t)\,dt}{2\pi|\sin((t-\phi)/2)|^b}
=J_b\left(1-\frac{b\cos\phi}{2-b}\right)
\le\frac{2J_b}{2-b},\qquad
J_b=\frac{\Gamma((1-b)/2)}{\sqrt\pi\,\Gamma(1-b/2)}.
$$
Indeed the first cosine coefficient of $|\sin(t/2)|^{-b}$ is $J_b-2J_b(1-b)/(2-b)=bJ_b/(2-b)$; its sine coefficient vanishes. The supremum is increasing in $b$ since the pointwise denominator is at most one. Taking $b=4s$ gives the factor in the theorem. A constant polynomial has normalized inverse moment one.

Apply the one-angle bound successively in the patch links, keeping the axis arbitrary and setting the current link to the identity at the end of each integration. For a conditional slice whose value at the identity vanishes, use the unnormalized bound with right-hand side $+\infty$. Tonelli and the subsequent steps end at the nonzero common anchor of modulus $M$. This proves the displayed estimate and excludes a positive-measure zero set on the original patch.

The original Euler-angle estimate also holds. In the doubled Euler cover the middle angle has density $|\sin t|/4$ on the full circle, at most $\pi/2$ times uniform probability. The outer angles are uniform. In uniform angle the preceding root estimate costs at most $J_{4s}\le(1-4s)^{-1}$ by $\sin x\ge2x/\pi$ for $0\le x\le\pi/2$. This establishes even the Euler bound $[(\pi/2)(1-4s)^{-3}]^r$. The sharper one-link Haar constant and the range $s<1/4$ are optimal in the general bandwidth-two rotation-polynomial class. The example $[(1+\operatorname{tr}R)/4]^2=\cos^4(t/2)$ saturates the one-link bound and has divergent inverse moment at $s\ge1/4$. Multiplication over links saturates the patch constant. This example supplies no claim of saturation by physical Pfaffians.

### Original signed Ward integrands

On a full finite lattice let $P_b$ be the oriented Pfaffian at the base mass and set the positive base density to $|P_b|$ times the Wilson weight. At an even thermal free torus $P_b$ is nonzero for every real mass because every temporal momentum has nonzero sine. For each of the eighteen elementary channels at a mass $m$, the unnormalized signed coefficient $G_m=P_m Y_m$ is a finite sum of complementary Pfaffians with bounded clover insertions: each term uses a single propagator before multiplication by $P_m$. Hence $G_m$ has a bounded polynomial extension in the fundamental links across singular fields. The signed base or importance-weighted endpoint observable in that channel is $G_m/|P_b|$ on the support of the positive base law. Its $(1+s)$-moment has numerator
$$
\int e^{-\beta S_W}|G_m|^{1+s}|P_b|^{-s}\,dU.
$$
The full-patch theorem makes this finite. A single fundamental clover need not descend to $SO(3)$; the bounded numerator and Wilson density leave only the adjoint denominator in the Haar estimate. Finite real October gauge conditioning likewise contributes a bounded positive likelihood and a nonzero normalizer, including fixed observations of outgoing links under the actual noise. The assertion here concerns conditioning the original bare fine observables. A new terminal fermion penalty changes the Pfaffian and requires its own bandwidth proof.

On a restricted patch the estimate is uniform for $M/|P|$. Any bound for an unscaled channel also depends on its numerator, normalization and the actual $M$ of that fiber. The result controls individual signed reweighted channel integrands; it provides neither a variance bound, an expectation of an unweighted inverse at another mass, nor a lower bound for the determinant denominator of a Ward ratio.

### Patch refresh for the three-mass positive envelope

Write $W$ for the sum over the three masses of the maximum of their nineteen absolute components: the signed body and the eighteen signed Ward numerators. The rank argument also applies to each complementary Pfaffian, since projection onto retained rows and columns does not increase the rank of an angular coefficient of the skew precision. In the *fundamental* phase $e^{i\theta}$ the adjoint angle is $2\theta$. The complementary Pfaffian therefore has modes between $-4$ and $4$. Each of the two fundamental clovers contributes at most one further power in either direction, even when their supports overlap. Every individual leaf traverses a specified physical link at most once. Thus each signed component $F$ has frequencies between $-6$ and $6$ in every single-link fundamental phase.

Let $w=e^{-\beta S_W}$ with $\beta\ge0$. Conditional on all other bonds its link dependence is an exponential of a real linear quaternion staple of Euclidean norm $A\le6\beta$. Starting at an arbitrary quaternion $U$, set $q(\theta,n)=(\cos\theta,n\sin\theta)$. On at least half the axes $n\in S^2$ the linear coefficient of $\sin\theta$ in $\log[w(Uq)/w(U)]$ is nonnegative. Throughout $0\le\theta\le\pi$ on those axes one has $w(Uq)/w(U)\ge e^{-A(1-\cos\theta)}$. This choice depends on the staple and $U$ but is common to all component bounds. With $x=\tan(\theta/2)$,
$$
R(x)=(1+x^2)^6 F(Uq(2\arctan x,n))
$$
has degree at most twelve: $e^{i\theta}=(1+ix)/(1-ix)$ and both denominators clear on every mode.

An elementary bound avoids extrapolation on a subinterval. For $b>0$ apply the degree-fourteen shifted Legendre reproducing kernel on $[0,b]$ to $G(x)=x^2R(x)$. Since $G''(0)/2=R(0)$, $|P_j(t)|\le1$ for $-1\le t\le1$, and $|P_j''(-1)|=(j-1)j(j+1)(j+2)/8$,
$$
|R(0)|\le\frac{928200}{b^3}\int_0^b x^2|R(x)|\,dx,\qquad
928200=\frac14\sum_{j=2}^{14}(2j+1)(j-1)j(j+1)(j+2).
$$
The coefficient follows by differentiating $P_j(2x/b-1)$ twice at zero and using the shifted norm $b/(2j+1)$. The fundamental Haar radial probability is $16x^2dx/[\pi(1+x^2)^3]$. Since $1-\cos\theta=2x^2/(1+x^2)$, the positive integral on the half of admissible axes and $[0,b]$ gives
$$
w(U)|F(U)|\le
\frac{\pi\,928200}{8}\,b^{-3}e^{(9+2A)b^2}
\int w|F|\,dU.
$$
Taking $b^2=3/[2(9+2A)]$ yields the volume-independent one-link constant
$$
C_\beta=\frac{\pi\,928200\,e^{3/2}}{8}(6+8\beta)^{3/2}.
$$
The suggested alternative $4096\pi\sqrt e\,(1+6\beta)^{3/2}\sum_{j=0}^{12}(2j+1)P_j(3)$ is also sufficient. For that argument $\delta=(1+6\beta)^{-1/2}$, $b=\tan(\delta/2)\ge\delta/2$, the shifted point zero on $[b/2,b]$ has Legendre coordinate $-3$, $(1+b^2)^6\le64$, and the radial density there is at least $b^2/(2\pi)$.

At fixed links choose one maximizing component per mass. Summing their one-link estimates gives $wW\le C_\beta\int wW\,dU$ with the same constant. Iterating successively over $r$ unfrozen links bounds the conditional target density relative to patch Haar by $C_\beta^r$. Consequently the independent Haar proposal, Metropolized for this conditional target, minorizes the **normalized conditional target** with coefficient $C_\beta^{-r}$ on each nonzero fiber. For a refresh branch chosen with probability $h$ the coefficient is $hC_\beta^{-r}$. This conclusion concerns the actual clover envelope and Wilson density. Conditioning further on a real output of a finite October kernel preserves it with the additional ratio of a positive lower likelihood bound to its upper bound.

Gauge invariance permits a smaller exponent in both patch bounds. Freeze all rotations at vertices incident to any exterior bond. Let $i$ be the number of remaining vertices and $c$ the number of connected components of the patch graph having no frozen vertex. Choose one additional root in each such component. In every component take a forest reaching the frozen or chosen roots, one root per tree. Successive site rotations put $i-c$ tree links at the identity. Haar invariance leaves product Haar on the remaining links in this representative, and gauge invariance preserves the maxima, bodies and Ward components. Applying the same one-link arguments with the tree fixed replaces $r$ by $r-i+c$. On the connected full four-torus with $V$ sites this exponent is $3V+1$.
