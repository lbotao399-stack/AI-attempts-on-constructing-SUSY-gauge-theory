# Positive finite quadrature for the complete one-gluino link factor and its Ward marks

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [ce13f9ed][input]. In the November QCD source, `Grass.push` carries an arbitrary insertion through partial Grassmann integration. The chiral `Roll.paid` reads a marked integral with its original denominator. Here the integration variable is a compact gauge link. We evaluate every Grassmann coefficient before the remaining integrations. [QCD source][qcd] · [Chiral source][chiral]

## The unmarked link needs thirteen rotations

Freeze the exterior in the [independent-link selection](independent_wilson_link_marginal.md). In the staple frame the remaining link has the form $J U$, where $J$ is the staple direction, and $U$ has normalized Haar density proportional to $\exp(s\operatorname{tr}_{\bf2} U/2)$ with $s\ge0$. Write $R=\operatorname{Ad}U$. The two rank-one spin copies in the rank-two Wilson bond projector give the one-particle matrix $R\oplus R$ after absorbing fixed endpoint basis maps. In the exponential of the hopping bilinear, each ordered coefficient is a signed minor of this matrix. This follows by expanding the exponential and antisymmetrizing the selected rows and columns. In the sectors with $p,q\in\{0,1,2,3\}$ rows of the respective copies, the minors are the entries of
$$
  (\wedge^p R)\otimes(\wedge^q R).
$$
Unequal row and column counts in either copy give zero. For degrees zero and three the exterior power is the identity scalar. For degrees one and two it is $R$ in the vector and oriented dual bases, respectively, since $R^TR=I$ and $\det R=1$. Thus the entire exponential uses only rotation polynomials of degree at most two. Fixed factors from $J$, the endpoint spin bases and the thermal seam act on the outside of this identity.

The possible spins in these tensors are $j=0,1,2$. Let $\rho_j$ denote the scalar by which the central link expectation acts in spin $j$. For $s>0$ integration at eigenangles $\pm\theta$ gives
$$
 \rho_j=\frac{I_{2j+1}(s)}{I_1(s)}.
$$
Indeed the Haar weight is proportional to $\sin^2\theta\,d\theta$, and the character is $\sin((2j+1)\theta)/\sin\theta$. The cosine integral for the modified Bessel functions $I_n$ gives $I_{2j}-I_{2j+2}=2(2j+1)I_{2j+1}/s$ in the numerator. Dividing by the dimension $2j+1$ and the corresponding vacuum integral gives the formula. At $s=0$, $\rho_0=1$ and $\rho_1=\rho_2=0$.

Let $c=\cos(2\theta)$ be the cosine of the adjoint rotation angle. The spin-one and spin-two characters give the two moments
$$
 \mathbb Ec=(3\rho_1-1)/2,\qquad
 \mathbb Ec^2=(5\rho_2-2\mathbb Ec+1)/4 .
$$
Replace the law of $c$ by atoms at $1$ and
$$
 c_* =1-\frac{\mathbb E[(1-c)^2]}{\mathbb E[1-c]} .
$$
Assign the second atom weight $w=(\mathbb E[1-c])^2/\mathbb E[(1-c)^2]$. For every finite $s$ the continuous law has full support, hence $-1<c_*<1$ and $0<w<1$. The two atoms reproduce the first two moments of $1-c$ directly.

For the second atom take the twelve equally weighted axes through the oriented vertices of a regular icosahedron. With $\tau=(1+\sqrt5)/2$ they are the cyclic permutations of $(0,\pm1,\pm\tau)/\sqrt{1+\tau^2}$. Their counting average integrates all sphere polynomials of degree at most five. Sign symmetry removes any odd exponent. The remaining second moments are $1/3$. The fourth moments of one coordinate and of two distinct squared coordinates are $1/5$ and $1/15$, respectively, by $\tau^2=1+\tau$. These are the spherical moments. At angle $\arccos c_*$ each rotation matrix entry has axis degree at most two by Rodrigues' formula. The product of two has degree at most four. Consequently these axes give the exact orbital average; the two radial atoms reproduce its spin-zero, spin-one and spin-two characters. Rotate the resulting matrices by $\operatorname{Ad}J$ on the left. The identity with weight $1-w$ and the twelve rotations with weight $w/12$ integrate **all** hopping coefficients simultaneously. At $s=0$ the identity weight is $1/10$ and $c_*=-2/3$.

The degree-six hopping coefficient illustrates the effect of the interaction at every stiffness. The coefficient using all rows of both copies, in ordered-minor units, has conditional value $\det(R)^2=1$. Replacing each hop by its mean gives $\rho_1^6$. The difference satisfies $\lim_{s\to\infty}s(1-\rho_1^6)=24$ by the [one-link recurrence](independent_wilson_link_marginal.md). This is an exact component of the source polynomial.

## Twenty-six fundamental links also integrate a clover

A single fundamental clover leaf is linear in each of its four distinct oriented link matrices, with other links held fixed. Inverses are also linear in the real unit quaternion entries. A two-clover, single-history Ward summand at the original times $0$ and $N/3$ (including the neighboring derivative cuts) uses at most one fundamental occurrence per selected bond at $N\ge36$: the two plaquette supports are disjoint in time. The four leaves at an insertion are added linearly. The two histories in a determinant have separate gauge variables. Expand these linear combinations before applying the rule. [Original physical rows](finite_thermal_negative_ward.md)

Put $x=\operatorname{tr}_{\bf2}U/2$. In quaternions $U=(x,\sqrt{1-x^2}\,n)$ with $n$ uniform on the unit two-sphere and independent of $x$. The normalized radial density is proportional to $e^{sx}\sqrt{1-x^2}$ on $[-1,1]$. Each entry of $R$ is quadratic in the quaternion entries. The reduced minors above have quaternion degree at most four. One additional fundamental matrix or its inverse raises the bound to five. Average on the same twelve axes at each $x$. Every surviving monomial contains an even number of imaginary factors, so the result is an ordinary polynomial in $x$ of degree at most five.

In this radial law let the monic quadratic $p$ be orthogonal to $1,x$ with the additional weight $1-x^2$. It has two simple interior roots: with fewer than two interior sign changes, multiplication by the product of the sign-change factors contradicts orthogonality. Use these roots and the endpoints $-1,1$ as four nodes. Divide each polynomial of degree at most five by $(1-x^2)p(x)$. The quotient has degree at most one, so the product with the divisor integrates to zero. The cubic remainder is recovered by nodal interpolation. All four weights are strictly positive. To see this at either endpoint, integrate $(1\pm x)p(x)^2$ normalized to one at the corresponding endpoint. At either interior node integrate $(1-x^2)(x-\text{other interior node})^2$ normalized to one there. Each polynomial vanishes at the other three nodes, is nonnegative and has degree at most five.

Each interior node needs twelve axes. At $x=\pm1$ the axis drops out of the fundamental link, giving $2+2\cdot12=26$ positive nodes in all. Multiply each by $J$ on the left, retaining its fundamental lift in the clover. At $s=0$, $p(x)=x^2-1/6$ with weights $1/20$ at each endpoint and $9/20$ at each interior node. For general $s$ the entries of the quadratic's moment equations and the weights are determined by derivatives through order five of the original one-link normalizer $Z(s)$, since $\mathbb E[x^k]=Z^{(k)}(s)/Z(s)$.

Apply the rule successively to the independent selected links, preserving the Wilson normalizers and the exterior gauge integral. This gives both undivided B08 determinants, including singular gluino matrices, using the original oriented Berezin coefficients. The same 26 nodes may be used on unmarked links. The quadrature is exact for the polynomial insertions just specified. The exterior integral of the signed determinant and its cutoff-uniform lower-side sign remain open.

## An exact marked rule with deterministic angular support

For locality estimates choose the three interior Gaussian quadrature nodes in the same radial probability with **no** extra weight. They are the roots of its monic orthogonal cubic. They lie in the open interval by the sign-change argument, integrate degree five by polynomial division, and have positive weights by integrating the square of each cardinal quadratic. Use twelve axes at each node. These 36 fundamental links also reproduce the original clover rows. At zero stiffness the nodes are $0,\pm1/\sqrt2$ with weights $1/2,1/4,1/4$.

For $s>0$ write $y=s(1-x)$. Its probability density is proportional to
$$
 y^{1/2}e^{-y}\big(1-y/(2s)\big)_+^{1/2},\qquad 0<y<2s .
$$
The subscript $+$ means positive part. The largest of the three Gaussian nodes in $y$ is the maximum of $\mathbb E[y|p|^2]/\mathbb E[|p|^2]$ over nonzero real polynomials $p$ of degree at most two. Indeed degree-five exactness makes the quotient a weighted average of the nodes; the cardinal quadratic at the largest node attains equality.

Remove the decreasing last factor from the density. For each $p$, removal increases the quotient: under the probability proportional to $|p(y)|^2 y^{1/2}e^{-y}\,dy$, the covariance of $y$ with the decreasing factor is nonpositive by integrating the product of their differences at two independent arguments. The largest node is therefore at most the largest root of the monic cubic for the gamma density $y^{1/2}e^{-y}$. Integration by parts gives consecutive moment ratios $j+3/2$ from order $j$ to $j+1$. Consequently that cubic is
$$
 y^3-\frac{21}{2}y^2+\frac{105}{4}y-\frac{105}{8}.
$$
It is positive at $57/8$ and increasing for $y\ge57/8$. At fixed polynomial degree the moments converge to the gamma moments as $s\to\infty$ by domination; hence the largest node tends to this largest root. Furthermore every positive rule exact through quaternion degree five must have a point at least as far in $y$ as the largest Gaussian node. Apply degree-five exactness to $y|p(y)|^2$ and $|p(y)|^2$ for its maximizing quadratic. Thus the three shells minimize the outer radius in this class of positive rules.

The squared chord of an emitted unit quaternion from the staple direction $J$ in the fundamental representation's quaternion norm is $2(1-x)$. At nonzero staple length $L$ and $s=\beta L$, every node satisfies
$$
 \|JU-J\|^2<\frac{57}{4\beta L}.
$$
For the original six incident plaquettes with fundamental half-traces $q_p$, every emitted configuration, at every exterior, also satisfies
$$
 \sum_{p\ni e\;\mathrm{plaquettes}}(1-q_p)
 =6-Lx\le 6-L+\frac{57}{8\beta}.
$$
At $L=0$ the sum is exactly six. The minimum at this exterior is $6-L$. On the even-period schedule every plaquette has exactly one selected edge; hence these bounds hold simultaneously on every selected link for every term of the product quadrature. On flat exterior $L=6$ every emitted squared chord is less than $19/(8\beta)$. This support statement concerns the exact positive quadrature of the marked polynomial. The original absolute-Pfaffian law has its own angular distribution.

At the first admitted period $N=36$ with flat exterior, the three nodes in increasing $x$ lie in
$$
 (9184,9186)/10^4,\qquad(9675,9677)/10^4,\qquad(9922,9924)/10^4 .
$$
For this enclosure $86<24\log 36<8601/100$. At each bounding tilt sum the exponential Haar moments through degree 384 and enclose the positive series tails geometrically. The replay checks opposite signs at each pair of interval endpoints for the determinant of the three-by-three moment matrix of the form $\mathbb E[(x_0-x)pq]$ on quadratics; its zeros in $x_0$ are precisely the Gaussian nodes. Each ordered node is nondecreasing with the tilt. Indeed for each nonzero $p$ the derivative of the Rayleigh quotient in the real coordinate $x$ is the variance of $x$ under the probability tilted by $|p|^2$; apply the finite-dimensional min-max formula with the same polynomial subspaces at both tilts.

There is also an exterior spectral test. Set each selected link to its maximizing staple $J$ (arbitrary at zero staple), obtaining the original centered Wilson matrix $D_m(J)$ at bare mass $m$. Along each selected line the forward and backward Wilson projectors are the two complementary orthogonal spin projectors for its axis. In these spin subspaces the difference $D_m(JU)-D_m(J)$ acts as a forward or a backward weighted shift. The diagonal mass cancels. Different lines have disjoint sites; the thermal seam only changes a unit sign. The same argument applies to the line segments kept on odd periods. Thus its operator norm is exactly the maximum of $\|\operatorname{Ad}U-I\|$ over selected bonds (zero on the empty list). This equality uses the source's unit directed Wilson hop. For $x=\cos\theta$ the adjoint norm difference is $2\sqrt{1-x^2}$. On the shortest adjoint path from the identity to that rotation it never exceeds its final value. Each such path lifts continuously to a fundamental link; if the lift ends at the opposite central sign, the Pfaffian has the same endpoint value since it uses only adjoint transports.

It follows that if the smallest singular value of $D_m(J)$ **strictly exceeds** the largest $2\sqrt{1-x^2}$ among the three radial nodes on every selected bond, every vacuum Pfaffian in the exact 36-node product has the sign of the centered Pfaffian. This proves its conditional integrated sign on those exteriors by positivity of the quadrature weights, including when $m<0$. For $L>0$ the explicit upper bound on each such perturbation is $\min(2,\sqrt{57/(\beta L)})$. The proof is singular-value stability on the entire path and continuity of the oriented Majorana Pfaffian. The Ward cofactors retain separate signs. Applying this criterion over the remaining exterior gauge law at the physical endpoint is open.

[Exact exterior-linear plus cubic reduction of the native four-leaf mark](integrated_four_leaf_ward_source.md). [Exact sphere moments, all minor sectors and Haar radial checks](check_finite_wilson_link_cubature.py).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ce13f9ed3814340764c25597d0bb556e1c96a2a0
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
