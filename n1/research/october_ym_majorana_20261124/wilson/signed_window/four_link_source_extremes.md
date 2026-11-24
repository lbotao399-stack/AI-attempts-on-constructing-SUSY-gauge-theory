# Nearly traceless faces with complementary Majorana insertions

Use the actual Wilson plaquette weight on an $N^4$ periodic lattice. Write $q_P=\operatorname{tr}_{\mathbf2}U_P/2$, and $F_k$ for the comass of the original complementary degree-$2k$ tensor. At each fixed cutoff the probability proportional to $e^{-\beta E}F_k\,dH$ is defined whenever its integral is positive. All bounds below are uniform in $k$ and the real mass. Let $\beta/\log N\to b>0$, and assume $b[1+20(1-\cos(\pi/8))]<4$, as holds at the submitted $SU(2)$ value $b=11/(3\pi^2)$.

For any $d>0$ and $a>0$ satisfying
$$
 a+5d<4-b[1+20(1-\cos(\pi/8))],
$$
the number of elementary faces with $|q_P|\le N^{-d}$ exceeds $N^a$ except on a set of probability at most $\exp(-N^a)$ for all sufficiently large $N$. For $d>4$, the probability of even one such face tends to zero. For the pure Wilson law the first inequality improves to $a+d<4-b[1+20(1-\cos(\pi/8))]$. The same exceptional sets have vanishing signed-normalized variation for each fixed source degree in the [physical mass interval](five_mode_link_window.md).

## A one-link upper density

Condition on every other link, so the positive conditional weight is $w(U)F_k(U)$, with $w$ proportional to $\exp(t\langle h,U\rangle)$ for a fixed unit quaternion $h$ and $0\le t\le6\beta$. At any $U_0$, take a unit tangent direction for which the first derivative of $\log w$ is nonnegative. Such directions occupy at least half the tangent sphere. On its unit-speed great circle $U(u)$,
$$
 w(U(u))\ge e^{-1}w(U_0),\qquad
 0\le u\le v=\min(1/2,(1+t)^{-1/2}).
$$
The [five-mode bond calculation](five_mode_link_window.md) shows that $Q(x)=(1+x^2)^2T(\arctan x)$ is a degree-at-most-four tensor polynomial for the unnormalized tensor $T$ along this circle. Evaluation at zero on scalar quartics is a bounded functional for the norm $\int_0^1 |Q(s)|s^2\,ds$, by finite dimensionality. Apply this to a dual functional attaining $\|T(0)\|$ and rescale $x=s\tan v$. Since $\sin^2u\,du=x^2\,dx/(1+x^2)^2$, this gives
$$
 \int_0^v F_k(U(u))\sin^2u\,du\ge c v^3 F_k(U_0).
$$
Great-circle polar coordinates have this radial Haar density. Integrating over the favorable directions bounds the conditional density relative to Haar by $C(1+6\beta)^{3/2}$, even when the tensor vanishes at other links. Zero conditional normalizers are null exteriors. Haar mass of a trace slab is at most $C\varepsilon$. A union over $6N^4$ faces now gives the asserted upper estimate for $d>4$.

## Four links with a prescribed small trace

Condition on the exterior of four oriented boundary links of a single face. Start at a maximizer of the conditional Wilson factor $w$ on those four links. The [four-link rotation](october_traceless_plaquettes.md) gives a configuration with traceless central product and weight at least $\max w\,\exp\{-\beta[1+20(1-\cos(\pi/8))]\}$. In the rest of this calculation put $v=1/[100(1+\beta)]$. The weight loses at most another fixed factor if all links move by $Cv$.

Take the first three links and the oriented product as the four independent Haar coordinates. About each of the three link centers use three successive rotations about an orthonormal Pauli frame as angle coordinates. Parametrize the product by its fundamental class angle $\pi/2+u$ and two rotations of its central unit axis, about two perpendicular tangent axes. With each of these twelve real angular variables in a fixed sufficiently small interval about zero, the chart has upper and lower bounds on its Haar Jacobian uniform in the centers and frames. Restrict the eleven angles other than $u$ to $[-v,v]$. The last angle ranges in $[-\varepsilon',\varepsilon']$, where $\varepsilon'=\min(v,\varepsilon)$. Every such point lies in the stated $Cv$ neighborhood and has $|q_P|\le\varepsilon$.

We compare the tensor mass of this rectangle to its supremum on the whole four-link group. Every matrix entry of the original complementary tensor is a polynomial of bounded degree in each of these four unit quaternions, independently of volume and $k$: the one-link-dependent skew block has nonzero entries only on the two endpoint sites, with 24 available Grassmann generators; the adjoint link entries have quaternion degree two. Thus in the chart the tensor is a trigonometric polynomial of a fixed bounded degree in each real angle. The fourth link is the inverse prefix of the first three times the prescribed product, with the original orientation. Quaternion products preserve a fixed degree bound in these twelve angles. For the variable $u$ alone the other three links and the axis are fixed, so the fourth link runs on one geodesic and has precisely the allowed five modes in $e^{2iu}$.

For detail on the uniform constants, take a scalar dual functional of norm one attaining the global tensor supremum at one configuration. On the global space of scalar polynomial restrictions just described, the supremum on each fixed-radius real chart controls the global supremum. Indeed otherwise take a uniformly convergent subsequence of global-supremum-one polynomials in this finite-dimensional space and a convergent subsequence of centers and frames. Its limit would vanish on an open set of the connected real-analytic four-link group, hence everywhere. On the chart restrict one angle at a time. A scalar trigonometric polynomial of degree $j$ is a Laurent polynomial in $e^{ix}$ of powers $-j$ through $j$. On an interval $[-h,h]$, partition into $2j+1$ separated interior subintervals of lengths $c_j h$, and take a point of modulus no greater than the subinterval mean in each. Lagrange interpolation of $e^{ijx}$ times the original polynomial bounds its value anywhere on the full angle interval by $C_j h^{-(2j+1)}$ times the small-interval integral of its modulus. Node separations on the unit circle are bounded below by $c_jh$; factors in each interpolation numerator are bounded by two. For the five modes in $e^{2iu}$ this same proof with five nodes costs at most $C(\varepsilon')^{-5}$. Iterating these scalar inequalities and using the bounded chart Jacobian gives, for an absolute finite $M$,
$$
 \int_{\mathrm{rectangle}} F_k\,dH\ge
       c v^{M}(\varepsilon')^5\sup F_k.
$$
The supremum is over all four links with the given exterior. It may occur far from the gauge maximizer. Comparing the conditional integral to $\max w\sup F_k$ proves a conditional success probability at least $c v^M(\varepsilon')^5\exp\{-\beta[1+20(1-\cos(\pi/8))]\}$. For a constant tensor direct Haar volume gives $c v^{11}\varepsilon'$ in place of $c v^M(\varepsilon')^5$.

Choose at least $cN^4$ faces with disjoint edge sets. Conditional on the complement of any one edge set, the other selected trace events are measurable. If $p$ is the preceding uniform lower probability and $J$ is the number of successes on these faces, successive conditional expectations give
$$
 \mathbb E e^{-J}\le[1-(1-e^{-1})p]^{cN^4}.
$$
Set $\varepsilon=N^{-d}$. The strict exponent margin makes $N^4p/N^a\to\infty$, proving the stated bound by Markov's inequality. On the physical sign-controlled interval, $\int e^{-\beta E}F_k\,dH/Z_m\le C(m+D_N)^{-k}$ with a fixed relative mass margin, hence at most a fixed power of $\log N$ for fixed $k$. This factor preserves both vanishing exceptional estimates. The positive tensor laws themselves require no sign or critical-mass assumption.
