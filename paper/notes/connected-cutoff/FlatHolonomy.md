# Two flat backgrounds distinguish the auxiliary weight at every positive heat time

This finite test rules out deleting the heat prefactor by a scalar vacuum
factor and a shift of the plaquette coupling. The test does not rule out
a comparison after integrating and fitting the two flows.

Use $N=2$ on the fermion lattice and $2N=4$ on the fine lattice. The cut
is 1 in each direction. Compare the identity configuration with the
following fine links, using the Pauli matrices of `Paper.Step01`,

$$
U(y,j)=
\begin{cases}
i\sigma_3 & j=0,\quad y_0=3,\\
1 & \text{otherwise}.
\end{cases}
$$

Here $i$ multiplying the matrix denotes the imaginary unit. In the paper's
zero-based Pauli indexing this matrix is `Complex.I • pauli 2`. Every
plaquette is the identity. Each 0-link in a plaquette is paired with its
inverse at the same 0-coordinate. Therefore both configurations have
identical positive Wilson weights for every allowed cutoff function and
every coupling. Both are regular. The two-hop link
$U(2x+1,0)U(2x+1+e_0,0)$ has the twist precisely at $x_0=1$.

Let $T_j$ denote the signed covariant hop of `Paper.hopping`. On this
two-site circle $T_j^2=-1$ for an untwisted link, from one antiperiodic
crossing. All four hops commute. Since
$\operatorname{Ad}(i\sigma_3)=\operatorname{diag}(-1,-1,1)$, the twisted
hop has $T_0^2=1$ on the first two colors, and $T_0^2=-1$ on the third.
The hops are unitary, so $T_j^*=-T_j$ when $T_j^2=-1$, and $T_0^*=T_0$
when $T_0^2=1$.

With $H=\gamma_5 W$ for the paper's Wilson matrix $W$, the untwisted
sector gives

$$
W=3+\sum_{j=0}^3\gamma_j T_j,\qquad
H^2=9-\left(\sum_{j=0}^3\gamma_j T_j\right)^2=9-\sum_{j=0}^3 T_j^2=13.
$$

In either twisted color the corresponding formula is

$$
W=3-T_0+\sum_{j=1}^3\gamma_j T_j,\qquad
H^2=(3-T_0)^2-\sum_{j=1}^3 T_j^2=13-6T_0.
$$

$T_0$ interchanges the two sites and has trace zero, so its $+1$ and
$-1$ eigenspaces have equal dimension. Each color has $2^4\cdot4=64$
components. Thus the spectra of $H^2$ with multiplicity are

| background | 7 | 13 | 19 |
|---|---:|---:|---:|
| identity | 0 | 192 | 0 |
| twisted | 64 | 64 | 64 |

In particular the difference in $\operatorname{Tr}|H|$ is
$64(2\sqrt{13}-\sqrt7-\sqrt{19})>0$. For the actual finite heat
prefactor the difference of the log weights is strictly positive for all
$u>0$,

$$
96\log\cosh(u\sqrt{13}/2)
-32\sum_{s\in\{7,13,19\}}\log\cosh(u\sqrt s/2)>0.
$$

`FlatHolonomy.lean` proves this last strict inequality. Cauchy's mean
value theorem compares increments of $\log\cosh t$ with those of $t^2$.
The ratios decrease strictly because

$$
\frac{d}{dt}\frac{\sinh t}{t\cosh t}
=\frac{t-\sinh t\cosh t}{(t\cosh t)^2}<0,
\qquad \sinh(2t)>2t\quad(t>0).
$$

The matrix calculation and the interpretation of these spectra are analytic
arguments. The scalar inequality is kernel checked. This is an obstruction
to a pointwise identification using only plaquette data. It says nothing
against the desired vanishing of the difference of normalized marked
averages in a continuum limit.

A separate finite check, `python3 -I -B flat_spectrum.py` with SymPy 1.14,
constructs both 192 by 192 matrices from the explicit gamma matrices, fine
links and antiperiodic cut. It verifies hermiticity, the identity
$(H^2-7)(H^2-13)(H^2-19)=0$ and the traces of the three spectral projectors
by exact arithmetic. The returned multiplicities are `(0,192,0)` and
`(64,64,64)`. This is an executable check of the finite example.
