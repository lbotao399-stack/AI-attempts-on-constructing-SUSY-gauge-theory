# A surface term that no positive scalar kernel can remove uniformly

[The diagonal subtraction](plane-weight.md) · [Best scalar without a positivity constraint](finite-column.md) · [Wilson conventions](regulator.md) · [Exact checks](check_finite_column.py)

Take even matter period $N\ge4$. Glue two positive half histories
as in [the reflection calculation](plane-weight.md#reflect-each-half-into-itself).
For the positive Wilson projection $P$, the exponent of the occupied
coefficient is $uT$ at time $u$, with
$T=\operatorname{Tr}(H_WP)=\operatorname{Tr}|H_W|/2$.

The previous upper bound for the difference of the diagonal and
mixed exponents counts $12N^3$ crossing slots. The power of $N$
is attained. For each $0<\epsilon\le 2^{-26}$ there are two
histories $V,W$ with all fine plaquette distances at most
$\epsilon/4$ such that

$$
 \boxed{2^{-19} N^3\epsilon^2
 \le \Delta T(V,W)
 =\tfrac12 T(V,V)+\tfrac12 T(W,W)-T(V,W)\le12N^3 .}
$$

For a fixed smooth cutoff take $\epsilon$ sufficiently small that
all these plaquettes have positive weight. For the sharp law of
radius $t$ take $\epsilon\le4t$. The estimate holds at the specified
links before integration.

## What positivity costs

Fix the plane links. Suppose the scalar multiplying the finite
evolution is a positive semidefinite kernel $M$ of the halves.
This condition suffices for entrywise multiplication to preserve
every positive form, by tensoring their Gram vectors. It is also
necessary for that purpose, by testing the all-ones matrix.

Compare the scaled exterior state to the unit occupied wedge $v_P$
at each of the four gluings. Write $E$ for the largest error in
norm, equivalently the largest error over [all norm-one insertions](finite-column.md#the-least-error-over-all-scalars).
At a gluing $(V,W)$ the coefficient of $v_P$ in the finite state
is exactly $e^{uT(V,W)}$. Thus

$$
\begin{aligned}
 1-E &\le e^{uT(V,W)} |M(V,W)|\\
 &\le e^{uT(V,W)}\sqrt{M(V,V)M(W,W)}\\
 &\le (1+E)e^{-u\Delta T(V,W)},\\
 E &\ge \tanh\big(u\Delta T(V,W)/2\big).
\end{aligned}
$$

Even optimization over the evolution time cannot give uniform
convergence. For $u\ge1$ use the displayed lower bound. For
$0\le u<1$ use the [unconstrained minimum](finite-column.md#the-least-error-over-all-scalars)
at any one gluing. There are $6N^4$ pairs and $|h_j|\le7$, so
$E^2\ge1-(1+e^{-28})^{-6N^4}$. If $N^3\epsilon^2\to\infty$,
the infimum over times and positive semidefinite multipliers of
the worst error tends to **one**. The zero kernel gives the upper
bound one. One can even take $\epsilon=1/N$ eventually, if allowed
by the plaquette cutoff.

## Two adjacent layers

On the fine lattice put every link equal to one except the spatial
links in direction 1 at fine time $1$. In a positive half set every
such link to $\exp(\mathrm i x\sigma_3/4)$, with $\sigma_3$ the
diagonal Pauli matrix. Take $x=\epsilon$ in $V$ and $x=-\epsilon$
in $W$. The other half changes the layer at fine time $-1$.
Only temporal plaquettes incident on one of the two layers change,
by distance $2|\sin(x/8)|\le|x|/4$. The plane links agree.

The two matter slices at these fine times are adjacent. A two-link
hop gives phases $1,e^{\mathrm i x},e^{-\mathrm i x}$ in the three
adjoint colors. Write $x,y$ for the two layer angles. After spatial
Fourier transformation the charged colors replace $p_1$ by $p_1+x$
and $p_1+y$ on these slices, or by $p_1-x$ and $p_1-y$, respectively.
The neutral color cancels from the difference.

For each spatial momentum $p$ on the antiperiodic grid and the first
charged color, write $T_p(x,y)$ for the half trace norm of the
resulting $4N$ by $4N$ kernel. Reflection interchanges the layers.
Indeed time reversal of the sites followed by spin conjugation by
$\gamma_3\gamma_5$ sends $H_W$ to minus the kernel with exchanged
angles. The seam can be moved away from the chosen plane by site
signs. Thus $T_p(x,y)=T_p(y,x)$, and the two charged colors give

$$
 \Delta T(V,W)=
 \sum_{p\ {\rm spatial\ momenta}}
 \int_{-\epsilon}^{\epsilon}\!\int_{-\epsilon}^{\epsilon}
 \partial_x\partial_y T_p(x,y)\,dx\,dy .
$$

In fact the rectangle difference for one color is twice its
contribution to $\Delta T$. The second color gives the same difference.

## The mixed derivative at zero

For real $w$ first multiply $H_W+\mathrm i w$ on the left by
$\gamma_5$. At $x=y=0$ this gives the time Fourier symbol, with
$q=(2k+1)\pi/N$ the time momentum,

$$
\begin{aligned}
 d&=\sum_{i\ {\rm spatial\ axes}}(1-\cos p_i),\qquad s_i=\sin p_i,\\
 D_w(q)&=d-\cos q+\mathrm i\sum_{i\ {\rm spatial\ axes}}s_i\gamma_i
                  +\mathrm i\sin q\,\gamma_3+\mathrm i w\gamma_5,\\
 D_w(q)^\dagger D_w(q)&=(\zeta-2d\cos q)1,\qquad
 \zeta=1+d^2+|s|^2+w^2 .
\end{aligned}
$$

Here $|s|$ is the Euclidean norm of the three sines. Let
$G_{+-},G_{-+}$ be the two blocks of $D_w^{-1}$ between the
adjacent slices. At zero angles the derivative of either local block
of $D_w$ is $A=s_1+\mathrm i\gamma_1\cos p_1$. Then

$$
 \partial_x\partial_y T_p(0,0)=
 -\int_{\mathbb R}\operatorname{Re}\operatorname{tr}
       (G_{-+} A G_{+-} A)\,\frac{dw}{2\pi}.
$$

To check the factor, integrate
$\log\det((H_W^2+w^2)/(1+w^2))$ with measure $dw/(4\pi)$.
At an eigenvalue $\lambda$ the result is $(|\lambda|-1)/2$,
by differentiation in $|\lambda|$. The logarithm contains twice
$\log|\det D_w|$. Differentiating the first derivative
$\operatorname{Re}\operatorname{Tr}(D_w^{-1}\partial_x D_w)$
inserts $-D_w^{-1}(\partial_yD_w)D_w^{-1}$. The two derivative
matrices are supported on different slices. The integrable bound
below justifies the mixed derivative, or one can first take rectangle
differences at finite integration limits.

Use $\langle\cdot\rangle_q$ for the uniform average of the $N$
antiperiodic time momenta. Define the three moments by

$$
 (B,L,C)=\left\langle
 \frac{(1,\cos q,\cos^2 q)}{\zeta-2d\cos q}
 \right\rangle_q,\qquad S=B-C,\qquad \alpha=dL-C .
$$

Fourier inversion at distance one gives the two blocks, up to
interchanging the signs,

$$
 G_{\pm\mp}=\alpha-
 \mathrm i L\left(\sum_{i\ {\rm spatial\ axes}}s_i\gamma_i+w\gamma_5\right)
 \ \pm\ S\gamma_3 .
$$

Write $R$ for the common part of these two blocks. Since
$\gamma_3 A\gamma_3 A=1$, the cross terms in the trace cancel
and the quadratic term in $S$ gives $-4S^2$.
The Clifford relations give

$$
\begin{aligned}
 (RA)^\dagger RA &= (\alpha^2+L^2(|s|^2+w^2))1 ,\\
 RA+(RA)^\dagger &= 2(\alpha s_1+L s_1\cos p_1)1 .
\end{aligned}
$$

Multiply the second equation by $RA$, trace and take real parts.
The negative spin trace in the integral is

$$
\begin{aligned}
 -\tfrac14\operatorname{Re}\operatorname{tr}(G_{-+} A G_{+-} A)
 &= S^2-\alpha^2-L^2(|s|^2+w^2)\\
 &\quad+2(\alpha\cos p_1-Ls_1^2)^2
       +2L^2(s_0^2+s_2^2+w^2).
\end{aligned}
$$

The first line also has a sign. The identities
$\zeta B-2dL=1$ and $\zeta L=2dC$ give

$$
 S^2-\alpha^2-L^2(|s|^2+w^2)
 =B^2-L^2-L/d=\frac{1-(\zeta^2-4d^2)B^2}{4d^2}.
$$

Here $d>0$ by the spatial seams, and $\zeta>2d$ by the free gap.
Take the root $0<r<1$ of $r+r^{-1}=\zeta/d$. Summing the two
geometric series in $r e^{\pm\mathrm i q}$ and averaging gives

$$
 \sqrt{\zeta^2-4d^2}\,B
 =1+2\sum_{j\ge1\ {\rm windings}}(-1)^j r^{jN}
 =\frac{1-r^N}{1+r^N}.
$$

The sign $(-1)^j$ comes from the time seam. Every term in the
decomposed negative trace is now nonnegative.

## A lower bound independent of the period

Adding $\pi$ in each spatial direction permutes the grid and sends
$d$ to $6-d$. Thus at least half the momenta have $d\ge3$. For
these momenta and $1\le|w|\le2$,

$$
 \zeta\le44,\qquad \zeta-2d\cos q\le56,\qquad
 C\ge\frac1{112},\qquad
 L=\frac{2dC}{\zeta}\ge\frac{6}{112\cdot44}>2^{-10}.
$$

We used $\langle\cos^2 q\rangle_q=1/2$ for $N\ge4$. The full
negative spin trace is at least $8L^2w^2\ge2^{-17}$ there. The two
intervals of $w$ have total length two. Since $\pi<4$,

$$
 N^{-3}\sum_{p\ {\rm spatial\ momenta}}\partial_x\partial_y T_p(0,0)
 \ge 2^{-20}.
$$

Finally, for $|x|,|y|\le\epsilon\le1/2$ the two changed blocks of
$D_w$ are diagonal in the time sites. Their derivatives have norm one
and their second derivatives also have norm one. The perturbation
therefore has norm at most $\epsilon$, and the gap of the Hermitian
kernel remains at least $1/2$. With $\rho=\sqrt{1+w^2}$ the inverse
norm is at most $2/\rho$. Subtracting the inverses costs at most
$2\epsilon/\rho^2$ by the resolvent identity, and subtracting the
derivative matrices costs at most $\epsilon$. Change the four factors
of the trace one at a time, using $|\operatorname{tr}X|\le4\|X\|$.
The variation is at most

$$
 4\left(2\frac{2\epsilon}{\rho^2}\frac2\rho
      +2\epsilon\frac4{\rho^2}\right)\le\frac{64\epsilon}{1+w^2}.
$$

Integration costs at most $32\epsilon\le2^{-21}$. The averaged
mixed derivative stays at least $2^{-21}$ on the rectangle.
Its area $4\epsilon^2$ proves the claimed bound.

This excludes a uniform approximation by scalar multipliers that
preserve all positive kernels. The two layers are allowed
backgrounds, without a lower bound on their probability. The
[normalized covariance problem](plane-weight.md#what-would-remove-the-extra-weight)
for fixed physical fields remains open.
