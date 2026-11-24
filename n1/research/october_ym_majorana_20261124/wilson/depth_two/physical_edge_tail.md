# Conditional mismatch under the complete zero-field Pfaffian tilt

Use the actual normalized side-three Wilson–Majorana block with its 81-path gauge kernel, arbitrary finite compatible volume, and original bare mass $m\ge0$. Fix any depth $j\ge2$. Set the final fermion and original sources to zero and integrate all final gauge links. Retain the earlier fine and intermediate links. The [repeated-kernel body](../intrinsic/iterated_cycle_body.md) is the physical positive gauge weight times its normalized transition kernels and the nonnegative Pfaffian
$$
\frac{\operatorname{Pf}\{C[D_W(m)+2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)]\}}
 {\operatorname{Pf}(C)}.
$$
The field-independent final contact prefactor cancels in this normalized history law. Its integral is strictly positive also at $m=0$ on the finite thermal torus by positivity near the identity history.

## One edge

Condition on the links through level $j-2$ and all links of level $j-1$ except the edge $e$. Write its SU(2) value as $U$. The final gauge kernels have integrated to one. Only the already normalized transition at $e$ and the displayed Pfaffian depend on $U$. Along each great circle
$$
 U=V(\cos\theta+i\,\boldsymbol n\cdot\boldsymbol\sigma\sin\theta)
$$
about any fixed $V$, the Pfaffian is a nonnegative trigonometric polynomial of degree at most 24. Indeed, $e$ occurs in the final forest of at most one output cell. Every path there uses it at most once. When $e$ is traversed in either direction its adjoint matrix is quadratic in the fundamental quaternion coordinates on the unit sphere. Consequently the varying 12-row block of $Q_{(j)}$ has entries of trigonometric degree at most two; the other history matrices are fixed. Its contribution to the full skew form is the pullback of the 12-dimensional coarse charge form by this row, of rank at most twelve and entry degree at most four. In the exterior-power expansion of the Pfaffian the seventh power of this summand vanishes identically at each $U$. Six varying factors therefore suffice, giving degree $6\cdot4=24$. The same argument includes a forest-independent edge with degree zero.

The actual incoming 81-path mean is $sV$, where $0\le s\le1$ is its quaternion norm. When $s=0$ take any unit $V$. With $t$ the incoming kernel stiffness and $d=\|U-V\|$ its fundamental operator chord, the conditional weight is
$$
 e^{-tsd^2/2}\,d\mu(U),\qquad d\mu(U)=F(U)\,dH(U).
$$
Here $F$ is the original complete Pfaffian, $dH$ is normalized Haar measure, and field-independent factors cancel. Conditionings with identically zero $F$ have zero marginal probability. No positive lower bound on this Pfaffian is needed.

## Uniform local mass comparison

For angular radii $0<\delta\le\pi/2$, $\delta\le\Theta\le\pi$, write $B_\delta$ for the Haar ball about $V$ with angular radius $\delta$. Set $n=49$. Then
$$
 \mu(B_\Theta)\le C_n(\Theta/\delta)^{n+2}\mu(B_\delta),
 \qquad C_n=\frac{\pi^2}{3}\left(\frac\pi2\right)^{n-1}(4n)^n.         \tag{1}
$$
On a fixed radial geodesic, multiplying $F$ by $z^{24}$ with $z=e^{i\theta}$ gives an ordinary polynomial of degree at most 48. Put $L=\delta/(4n)$. In each interval $[\delta/2+2kL,\delta/2+(2k+1)L]$, $0\le k<n$, choose a point $\theta_k$ with $F(\theta_k)$ at most its interval mean. For $k\ne l$,
$$
 |e^{i\theta_k}-e^{i\theta_l}|\ge (2/\pi)|k-l|L .
$$
For $0\le\theta\le\Theta$, every interpolation numerator satisfies $|e^{i\theta}-e^{i\theta_l}|\le\Theta$. Lagrange interpolation, taking absolute values and dropping the denominator factorials, gives
$$
 \sup_{0\le\theta\le\Theta}F(\theta)
 \le \frac{1}{L}\left(\frac{\pi\Theta}{2L}\right)^{n-1}
             \int_{\delta/2}^{\delta}F(\theta)\,d\theta .
$$
The chosen intervals are disjoint, and their contributions add because $F\ge0$. Multiply by $\int_0^\Theta\sin^2\theta\,d\theta\le\Theta^3/3$. On the comparison interval $\sin^2\theta\ge\delta^2/\pi^2$. Integrating over the axes $\boldsymbol n$ proves (1) in the exact SU(2) radial Haar law. In chord radii $0<r\le1$ and $R\ge r$ the corresponding angular radii obey $\delta\ge r$ and $\Theta\le\pi R/2$ (truncate $R$ at 2). Thus
$$
 \mu\{d\le R\}\le C_n\left(\frac{\pi R}{2r}\right)^{51}\mu\{d\le r\}.      \tag{2}
$$

## Physical conditional tail

For $ts\ge1$ take $r=(ts)^{-1/2}$. In the denominator the ball of chord radius $r$ costs at most $e^{1/2}$. In the numerator with the insertion $\exp(tsd^2/4)$ divide the full group into the shells $kr\le d<(k+1)r$, $k\ge0$. Equation (2) gives
$$
 \mathbb E\!\left[e^{tsd^2/4}\mid\text{other links}\right]
 \le e^{1/2}C_{49}(\pi/2)^{51}
       \sum_{k=0}^{\infty}(k+1)^{51}e^{-k^2/4}.
$$
For $0\le ts<1$ the expectation is at most $e$ since $d\le2$. Denote the maximum of these two explicit constants by $K$. Elementary exponential Markov inequality gives $\mathbb P(d>u\mid\text{other links})\le K e^{-tsu^2/4}$ for every $u\ge0$. In particular the conditional mean squared polar mismatch is at most $4\log K/(ts)$ when $ts>0$, by Jensen's inequality.

If all 81 incoming paths at $e$ have fundamental distance at most $\epsilon\le h/8$ from the incoming straight triple $W_e$, then $s\ge1-\epsilon$ and $\|V-W_e\|\le2\epsilon$. The adjoint operator mismatch from $W_e$ is at most $2d+4\epsilon$. Consequently, for $0<h\le1$,
$$
 \mathbb P\!\left(\|\operatorname{Ad}(U)-\operatorname{Ad}(W_e)\|>h
          \mid\text{other links}\right)
 \le \min\{1,K\exp[-t(1-\epsilon)h^2/64]\}.                        \tag{3}
$$
The constants are independent of volume, depth, mass and the earlier links. For any distinct prescribed penultimate edges satisfying their respective alignment hypotheses at the fixed earlier history, their joint conditional probability is bounded by the product of their bounds (3). To see this, condition on all other penultimate edges, bound the first indicator, then use the tower property and repeat. The argument needs no independence of the tilted edges. The theorem leaves the probability of incoming path alignment, nonzero final/source insertions and fixed output gauge links open. Negative bare mass need not give a nonnegative tilted Pfaffian.
