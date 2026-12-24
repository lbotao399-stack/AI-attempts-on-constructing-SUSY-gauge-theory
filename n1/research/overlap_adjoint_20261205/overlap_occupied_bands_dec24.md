# Uniform occupied bands for the physical box and the smooth columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [rectangular transfer (1)–(8)](overlap_occupied_determinant_dec24.md)
through **835a143ca56e1ce84097a9f63c3b14e886358fc1**.
We need estimates uniform in the incoming level **and** the
number of elementary steps combined in one block.

## 1. Two uses of the same calculation

Use $M,L$ powers of three, $M\ge1$, $L\ge3$.
At zero field the measured transfer from width $M$ to $LM$
in [chain (7)](overlap_occupied_chain_dec24.md) is a box column
times the square root of $(M+1)/(LM+1)$. The actual paths are
the composed tree paths. At nonzero field this continues to
be an ordered product, with all its original root choices.
For comparison we also treat the fourth power of the centered
average in the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(118.5), (118.12). It can be used as an additional unmeasured
integration coordinate by (2) of rectangular transfer.

In the following paired choices $j$ counts the convolutions in
the column, and $\theta_M$ is the multiplier in the graph:
$$
 \begin{array}{c|cc}
 &j&\theta_M\\\hline
 \text{measured box}&1&2/(M+1)\\
 \text{smooth comparison}&4&1/M .
 \end{array}                                                       \tag{1}
$$
The first is [the original reference symbol T2](claude_donor_transfer/blocked_art_safe.md)
**f32c6afd4918e3c49d92a965203223659535f0d1**.
The two agree at the bare level. The table changes no source
factor. A translation of the free offsets from a centered cell
to the actual box contributes the Fourier phase of that translation.
It is retained below.

In the donor gamma matrices put
$$
 \begin{aligned}
 k(q)&=-1+\sum_{\substack{1\le\mu\le4\\\mathrm{lattice\ axes}}}
                                  (1-\cos q_\mu),\qquad
 \omega(q)^2=k(q)^2+\sin q\cdot\sin q,\\
 h_M(q)&=\prod_{\substack{1\le\mu\le4\\\mathrm{lattice\ axes}}}
          \frac{\sin(Mq_\mu/2)}{M\sin(q_\mu/2)},\\
 v_M(p)&=\theta_M
 \sum_{\substack{r\in(\mathbb Z/M)^4\\\mathrm{aliases}}}
      h_M(q_r)^{2j}\frac{\sin q_r}{\omega(q_r)+k(q_r)},
                    \qquad q_r=(p+2\pi r)/M .
 \end{aligned}                                                       \tag{2}
$$
Use the positive branch of $\omega$ on real momenta,
removable values of the geometric sums and centered representatives
of aliases. The dot denotes the Euclidean bilinear product continued
to complex arguments. Write $\slashed v_M$ for the contraction
of $v_M$ with the lattice gamma matrices. The band projection is
$$
 P_M(p)=\tfrac12+\tfrac12\Gamma\,
       \frac{1-v_M\cdot v_M+2\mathrm i\slashed v_M}{1+v_M\cdot v_M}.
                                                                    \tag{3}
$$
It is the orthogonal projection onto the graph
$X_M=-\mathrm i(\slashed v_M)_{-+}$ over plus spin on the
punctured real torus. Indeed the top diagonal block is
$1/(1+v_M\cdot v_M)$ and the lower left block is $X_M$
times that scalar. At $M=1$ this is the positive Wilson
projection. These statements use the complete four-spin
matrix tensored with the identity in adjoint color.

## 2. A common analytic strip

There are constants $c,C>0$, independent of $M$ and of
either choice in (1), for which $P_M$ is analytic of norm
at most $C$ on $|\operatorname{Im}p|_\infty<c$.
For the centered real cube and
$|\operatorname{Im}p|\le c|\operatorname{Re}p|$ in a
sufficiently small strip, away from the origin,
$\|X_M(p)\|\le C/|\operatorname{Re}p|$.
At zero,
$$
 P_M(0)=P_-,\qquad
 \partial_\mu P_M(0)=
          \frac{\mathrm i\Gamma\gamma_\mu}{2M\theta_M}.              \tag{4}
$$

Here are details also for the single box. On the real cube,
writing $\hat q_\mu=2\sin(q_\mu/2)$,
$$
 \omega^2=1+\tfrac12\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}
                  \hat q_\mu^2\hat q_\nu^2,\qquad
 \omega+k\ge\tfrac12\hat q\cdot\hat q .
$$
On a fixed thin complex strip $\omega$ is analytic with
bounded derivatives. The gradient of $\omega+k$ vanishes at
zero, so its variation in an imaginary displacement $y$
is bounded by $C|y|(|\operatorname{Re}q|+|y|)$ on the cube.
Thus its modulus stays at least $c|\operatorname{Re}q|^2$
in the stated cone. The same bound applies to all nonprincipal
aliases on a fixed strip in $p$, since there
$M|\operatorname{Re}q_r|\ge\pi$. The geometric sum in a
nonzero alias component costs at most $C/(1+|r_\mu|)$
by the denominator sine bound. A zero component costs at most
$e^{|\operatorname{Im}p_\mu|/2}$ by its finite sum.
As $1\le M\theta_M\le2$, the nonprincipal sum $u$ in (2)
is uniformly bounded on this strip, with all derivatives
of any fixed order on a smaller strip. In fact it is
bounded by a constant times
$\sum_{r\in\mathbb Z^4\ \mathrm{aliases}}
\prod_\mu(1+|r_\mu|)^{-2}$, which converges.
The principal term gives the asserted conical bound.

For $q=p/M$ let $d=M\sin q$, $D=M^2(\omega(q)+k(q))$
and $A=M\theta_M h_M(q)^{2j}$, so $v_M=u+Ad/D$.
Here $D$ is the scalar in the removable-pole calculation,
not the physical operator. Put
$$
 H=D(1+u\cdot u)+2A d\cdot u+A^2(\omega(q)-k(q)).
$$
Using $d\cdot d=D(\omega-k)$ gives
$$
 \frac1{1+v_M\cdot v_M}=\frac D H,\qquad
 \frac{v_M}{1+v_M\cdot v_M}=\frac{D u+A d}H .                       \tag{5}
$$
The right hand numerators and $H$ are uniformly bounded on
a fixed strip since $\omega+k$ vanishes to second order.
At zero $H=2(M\theta_M)^2\ge2$, and away from a fixed
ball on the real cube $H\ge D\ge c|p|^2$. Bounded first
derivatives on a smaller strip give the uniform separation.
Equations (3)–(5) follow, including the factor $M\theta_M$
in the slope. The continuations agree on the overlapping cube
charts by periodicity. Every fixed polynomial moment of
the Fourier coefficients at a smaller exponential rate
is therefore bounded uniformly in $M$.

## 3. Actual spin structures and the index on the reference fields

For $M>1$ transport each Fourier coefficient of $2P_M-1$
along the displacement, averaged over all coordinate orders
with adjoint parallel transport. Sum on the cover and then
periodize, retaining the temporal sign. Take the positive
projection of the resulting Hermitian matrix, as in (118.6).
At $M=1$ use the original Wilson matrix itself. Write
$\eta$ here for the maximum fundamental plaquette chord.
All these projections are defined when $\eta\le\eta_0$
for one strictly positive constant independent of $M$.
For $M>1$ the square differs from the identity in row
and column sums by at most $C\eta$. Indeed in a product
replace the concatenated transport by one in the order
used by the product symbol. Sorting and canceling steps
costs at most $2\eta$ per swap on adjoint color and at most
the square of the sum of the two path lengths in swaps.
The free coefficients cancel and (5) pays that moment.
The same proof works for two different symbols under
multiplication. For $M=1$ use the original Wilson gap
on the entire physical collar.

The complex position coefficients commute with
$J_{\rm spin}$ followed by conjugation. This follows
from the real even grading coefficient, the real odd
vector in (5) multiplied by $\mathrm i$, and the donor
spin reality. The winding signs are real. Hence all real-link
bands are quaternionic. The following stronger rank statement
holds for each choice in (1) on the common small collar:
$$
   \operatorname{rank}_{\mathbb C}P_M(U)
      =\operatorname{rank}_{\mathbb C}P_1(U)
      \equiv\operatorname{rank}_{\mathbb C}P_+\pmod4 .               \tag{6}
$$
The ranks compared here are on the **same** lattice. We interpolate
the **involutions** so the two different graph poles do not
have to share a complex zero set.

On a fixed small ball, the involutions $2P_M-1$ and $2P_1-1$
are uniformly near $-\Gamma$ by (4)–(5). On the rest of
the cube both are graphs over plus spin with bounded graph
coordinates. To avoid any antipodal crossing between those
graphs, first flatten them to $+\Gamma$ outside that ball.
More precisely choose a smooth radial cutoff equal to one
on half the ball and zero outside the ball. Interpolate the
multiplier of each $v$ from one to this cutoff, leaving the
inner ball unchanged. The interpolation is smooth periodic
with all fixed derivatives bounded independently of $M$,
since it modifies the graph only away from its pole.
On the transition annulus the two vectors have positive dot
product: uniformly as $p\to0$,
$$
 \left|v_M(p)-2M\theta_M p/|p|^2\right|\le C .
$$
This follows from (2), $|h_M(p/M)-1|\le C|p|^2$ and the bounded
nonprincipal sum. Thus on the annulus the dot product of
the two unit vectors in the five Clifford coefficients
after multiplication by the common cutoff is bounded away
from $-1$. Indeed the stereographic vectors could be
antipodal only for opposite nonzero graph directions
with product of lengths one. The graph lengths on the
annulus are bounded and their dot product is nonnegative.
The inner ball has the previous common neighborhood of
$-\Gamma$ and outside the ball the two involutions coincide.
Normalize the straight interpolation in these five real
coefficients by their Euclidean length. It keeps all fixed
derivative bounds and the even and odd reflection laws.

This path has a common second absolute Fourier moment by
integration by parts at a sufficiently high fixed order.
Covariantization and the square estimate above preserve
a gap along the path on decreasing $\eta_0$ once. At the
$M=1$ end the transported free sign must still be compared
with the interacting Wilson sign. Use the free path
$H_{\rm Wilson}(p)((1-t)+t/\omega(p))$ and its transported
version. To check its gap, multiply by the transported
free inverse along this path. The free inverse has bounded
moments by $\omega\ge1$. The product differs from the
identity by at most $C\eta$ by the same sorting argument.
At $t=0$ the transport is exactly the original nearest-neighbor
kernel. Continuity of the finite spectral rank proves the
first equality of (6).

The second assertion of (6) is the untwisted case of
[the original index theorem §§2–4](nonabelian_center_index.md),
blob **2d17682fdcb527df320e3797973cdd1b4a13802c**.
Take $\eta_0$ also small enough that every plaquette is
in the positive support of the original weight. The statement
extends to any auxiliary choices of periodic or antiperiodic
directions, by interpolating the seam phases through flat
unitary scalar twists. The shifts stay unitary with unchanged
plaquette commutators throughout, so the Wilson gap persists.
Only the real endpoints are used for the paired orientations.

Consequently a change between two admissible reference
fields on this lattice can change occupied number only by
a multiple of four, including when the two fields are in
different components. The proof compares auxiliary ranks,
and does not assert that the actual gauge image stays in
this collar.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
