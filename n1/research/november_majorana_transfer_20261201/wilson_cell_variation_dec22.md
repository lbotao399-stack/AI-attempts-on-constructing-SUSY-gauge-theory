# Divergence of the absolute Wilson curvature coefficients on the physical tree

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Task](wilson_cell_test_target_dec22.md).
Input **d8d215e9d5eb684b995bf9cfc1c0eef8ec0c14cb**.

## 1. A test of the original integral on the entire mass cap

Take the **cube** of [raw readings (1)–(2)](wilson_raw_hierarchy_dec22.md),
blob **b355ea220a50f90b3e75e1b8234eab6e4d9ee00f**.
In particular $b=3^j$, $a=(36b)^{-1}$, $N=36b^2$,
$\beta=4/g^2=4\log N$, $|m|\le1/2592$. Use $b$ as the side
of every transport, even at the smallest separations. The
physical side stays $1/36$. Use the complete signed thermal
expectation with periodic gauge and spatial spin, antiperiodic
time and charge divisor as there. No second spin comparison
is required. Write $R_u$ for this transport to the root.
For planes $p,p'$ consider the coefficients
$$
 \frac{a^4}{3g^2}
          \left\langle R_u F_p(u)\cdot R_v F_{p'}(v)\right\rangle .
                                                                    \tag{1}
$$
The dot contracts the three colors with the given adjoint metric.
Below we only pair sites with the same root.

Let $\chi$ be a smooth function with compact support in a fixed
physical box, $0\le\chi\le1$ and $\int\chi(x)\,d^4x>0$.
Use a second, slightly larger fixed box for both arguments.
Multiply (1) by $\chi(au)$ and sum absolute values over ordered
pairs in the larger box with $h<|u-v|<3h$ in the Euclidean
lattice metric and with both sites in the same aligned cell of
side $Lh$. Denote the sum by $V_{j,h,L}(p,p')$. Here $h,L$ are
powers of three, $L\ge9$, and $j$ is large enough that $Lh$
divides $b$. We prove
$$
 \boxed{\begin{aligned}
 \liminf_{h\to\infty}\ \liminf_{j\to\infty}\ 
       \inf_{|m|\le1/2592} V_{j,h,L}(p,p')
 &\ \ge (1-3/L)^4\int\chi(x)\,d^4x
   \begin{cases}
       \log 3,&(p,p')=(01,01),\\
       (2/\pi)\log 3,&(p,p')=(01,02).
   \end{cases}
 \end{aligned}}                                                       \tag{2}
$$
In particular the absolute sum on the fixed box tends to infinity,
uniformly through the entire cap. Every fixed lower cutoff on the
fine separation is allowed. Thus modifying only exactly coincident
external arguments, or even a bounded number of fine layers about
them, cannot bound this sum. Equation (2) is an iterated bound.
It gives no lower bound linear in $j$.

## 2. A fixed annulus on the actual tree

Use $L,h$ fixed in taking $j\to\infty$. In an aligned $Lh$-cell
both paths start with the identical path down to that cell.
It cancels in (1) before integration, leaving the transporter
of lattice length at most $8Lh$. The original clover product
is then a fixed-diameter gauge singlet of the class of the
[signed patch estimate (1)](../joint65_20261211/wilson_patch_limit_dec12.md),
blob **626607a1cbf3dc60934ca61aba658e8ec6a4ce16**.
After division by $3g^2$ its expectation tends to
$P^{\rm cl}_{p,p'}(u-v)$, the one-color curl projection with
clover factors in [raw contact (1)](wilson_raw_contact_dec22.md),
blob **2d1df00f8f9f1c5991406ef89a9663de21c5bab2**.
There are three identical free color terms. The path entries
become identities in this fixed-patch calculation. All errors are
uniform in the mass and translates because the offset list is
fixed. In particular no claim about a growing patch is needed.

For a real smooth $\psi$ of modulus at most one supported in
$1<|x|<3$, put
$$
 w_L(x)=\prod_{i=0}^3(1-|x_i|/L),\qquad \theta_L=(1-3/L)^4.
$$
The coordinates $i$ here refer to the four Euclidean axes.
On the annulus $w_L\ge\theta_L$. Use the test
$\theta_L\psi((u-v)/h)/w_L((u-v)/h)$ on the indicated pairs
and zero elsewhere. Its modulus is at most one. The tested sum
of (1) with $\chi(au)$ tends to
$$
 \theta_L\int\chi(x)\,d^4x
   \sum_{\substack{n\in\mathbb Z^4\\\mathrm{site\ displacements}}}
                   P^{\rm cl}_{p,p'}(n)\psi(n/h).                   \tag{3}
$$
Indeed for fixed $n=u-v$ in the annulus the number of choices
of the two offsets in one $Lh$-cell is
$(Lh)^4 w_L(n/h)$. For each offset the quadrature at spacing
$aLh$ gives the integral times $(Lh)^{-4}$ with the original
$a^4$ weight. This cancels the overlap in the denominator.
The second site fits in the larger box for large $j$.

## 3. Exact mass of a continuum annulus

Use $\widehat\psi(\xi)=\int e^{-{\rm i}\xi\cdot x}\psi(x)\,d^4x$.
The sum in (3) tends as $h\to\infty$ to
$$
 \int_{\mathbb R^4}\Pi_{p,p'}(\xi)\widehat\psi(-\xi)
                     \frac{d^4\xi}{(2\pi)^4}.
$$
Indeed insert the Fourier representation of $P^{\rm cl}$, use
Poisson summation on $\psi(n/h)$ and unfold the images. The
other multiplier is the bounded periodic clover symbol at
$\xi/h$ and converges off zero to the stated projection.
The Fourier transform of $\psi$ is integrable. With
$\partial_i$ the Euclidean coordinate derivative, on this
open annulus the two kernels paired against $\psi$ are
$$
 \begin{aligned}
 -(\partial_0^2+\partial_1^2)\frac1{4\pi^2|x|^2}
   &=\frac{1-2(x_0^2+x_1^2)/|x|^2}{\pi^2|x|^4},\\
 -\partial_1\partial_2\frac1{4\pi^2|x|^2}
   &=-\frac{2x_1 x_2}{\pi^2|x|^6}.
 \end{aligned}                                                       \tag{4}
$$
The potential is obtained by integrating
$(4\pi t)^{-2}e^{-|x|^2/(4t)}$ over $0<t<\infty$. Thus any
distribution at the origin is excluded by the support of $\psi$.

For a uniform direction $\omega$ on the unit three-sphere,
$\omega_0^2+\omega_1^2$ is uniform on $[0,1]$, by polar
coordinates in the two coordinate planes. The mean of
$|1-2(\omega_0^2+\omega_1^2)|$ is $1/2$. In the plane of
coordinates $1,2$ the mean radius squared is $1/2$ and the
independent angle has mean absolute sine times cosine $1/\pi$.
Hence $\mathbb E|\omega_1\omega_2|=1/(2\pi)$. Multiply by the
area $2\pi^2$, the respective factors $1/\pi^2,2/\pi^2$ and
$\int_1^3 dr/r=\log 3$. Approximating the sign of each kernel
by smooth compactly supported tests bounded by one gives (2).
For example multiply the kernel divided by the square root of
its square plus a positive constant by an interior cutoff, then
send the constant to zero and exhaust the annulus.

The annuli of successive ternary $h$ are disjoint. Choose
arbitrarily many fixed large $h$ first, then take one cutoff
threshold for their finite list. Each contributes a common
positive amount by (2), also for every larger cutoff. This
proves the claimed divergence with the stated quantifiers.

## 4. All even orders and the topology of tests

Use $k$ fixed pairs with the same two planes as in either case
of (2). Take the $\chi$ for the successive pairs in disjoint
physical time intervals of positive separation inside the box.
Trace each pair of colors with its metric divided by three.
For each pair choose any of $q$ disjoint fixed annuli as above
and the corresponding test from (3). Multiply the $k$ tests.
For each of the $q^k$ choices the signed result tends to the
**product** of the $k$ expressions (3).

Here is the required factorization. Keep all offsets fixed
first, including the residue of $u$ in its $Lh$-cell. After
the pair contractions the common prefixes have canceled in
the integrand, so each pair is the bounded-length scalar of
[raw interval (1),(6)](wilson_raw_interval_dec22.md) divided by
three. Sum its spatial translates at each allowed time with
weights $a^3\chi(au)$ on the appropriate translated subgrid.
Their absolute sum is bounded, maximum at most $a^3$, and the
square root passes local sheets (1) by the fixed-box count of
[raw readings §3](wilson_raw_hierarchy_dec22.md). Reserve $a$
for each time sum. Use one fixed padding width $s$ for the
finite set of offsets and annuli. All intervals are disjoint
for large cutoffs and the exterior time gap exceeds $N/2$.
In the trace replace each interval by its scalar expectation
times $\varrho^{s/N}$ in order after that gap. The error at
each step tends to zero by raw interval (6), placing
$(N-2s)/2$ powers from the gap on its left and using the
$N/s$ norm of (1) for the remaining intervals. Indeed the
squared norm of the centered column is at most $C a^3+o(1)$.
The other exponents use the remaining half of the trace.
The time sums with their factors $a$ are bounded, and all
offset counts are fixed. Evaluating each scalar by §2 proves
the product assertion, uniformly in $m$. No probability
factorization of signed histories was assumed.

Take $\psi$ with positive pairing in §3 and all $q$ annuli
large enough that each pair contributes at least a fixed
positive amount in (3). Summing the $q^k$ tests gives a
test of modulus at most one by disjointness in each pair.
The full ordered coefficient sum in absolute value therefore
has lower limit at least $c_k q^k$ for some $c_k>0$ independent
of $q$. All labels are at different sites. For the exponential
with commuting tags the ordered tensor is symmetric. The
absolute sum of its power coefficients at degree $2k$ equals
the ordered absolute sum divided by $(2k)!$, by grouping
permutations including multiplicities. The color contraction
with weights $3^{-k}$ cannot increase this latter sum.
This proves divergence already on the unobserved cube with
$O=1$ and both odd tag lists empty. Keeping gauge observations
in the Fourier norm retains at least its constant coefficient.

At each cutoff the test values used for the lower bound can
be realized by continuous functions on the fixed compact box
of arguments, zero on **every** coincidence diagonal. Take
disjoint bumps of height at most one about the finitely many
distinct ordered tuples used, avoiding all other lattice tuples
and all diagonals. Thus the functional norms on this closed
subspace of continuous functions diverge. For any fixed choice
of the mass sequence, uniform boundedness gives a single
continuous test there with unbounded readings. This does not
assert divergence on a fixed smooth test. It also does not
decide the signed zero-momentum moments $K_b$ of
[the scalar comparison (3)](wilson_cell_contact_dec22.md).
Those moments sum over the displacements before taking a
modulus. The two operations are different already in (4).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
