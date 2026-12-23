# Summing Wilson electric pairs between two neutral intervals

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
at D01–D04. Human operator Li Botao. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Input and target](wilson_electric_time_target_dec22.md).
Keep the cube and the hypothesis on the two spin structures
of [energy (1)–(4)](wilson_electric_energy_dec22.md).

## 1. Spectral estimates for several intervals

Use the weighted columns of energy §1 with input $\Lambda$.
Composing an ordinary operator $A$ of length $s$ on the left
will mean $M\mapsto A M\Lambda^{-s}$. For example an unmarked
step acts by $\mathcal R_S$ in sector $S$. The adjoint for
the weighted column inner product acts by
$V\mapsto A^\dagger V\Lambda^{-s}$. This holds by taking
input columns, even with different source and target sectors.
Use $1$ for the neutral identity column of norm one. A product
of intervals of total length $s$ paired with $1$ therefore
has the remaining $\Lambda^{N-s}$ and the original divisor.

We need a larger class for the intermediate columns than
energy (3). Allow $0\le s\le C\sqrt N$ and
$$
                 \|M\Lambda^s\|_{N/s}\le N^p\tau^s                  \tag{1}
$$
for fixed $C,p$, using operator norm when $s=0$. Use any
fixed number of extra finite static slots and either the full
space or invariant restrictions. Their trace of the $N$th
power is at most a constant times $Z_1$ by energy (2).
The class is closed under the following operations a bounded
number of times, allowing $C,p$ to increase:

* bounded spatial multiplications and fixed constant
  contractions, sums of at most polynomially many columns
  with polynomial coefficients and a common target space,
* propagation by $\mathcal R_S^l$ through up to $C\sqrt N$
  unmarked steps,
* smooth ratio multipliers with support in a fixed compact
  subinterval of $(0,\infty)$ and two derivatives in $\log r$
  bounded by a power of $N$.

Indeed increase $s$ to the largest length when adding, use
Hölder as in energy (4) for all the propagations at once in
each uninterrupted stretch, and use its Fourier argument
for the multipliers. Only a fixed number of static tensors
is needed at any one point. We also use an electric interval
with bounded width and bounded paths. This is a fixed sum
of products of the first two operations with scalar costs
at most a fixed power of $1/h$, by temporal gauge as in
[tail §1](wilson_electric_tail_dec22.md). The estimates below
use (1) for high ratio tails only.

Write $\xi=N^{-3/4}$ and $\eta=N^{-1/8}$. Let $F_N(r)$ be
a smooth cutoff between zero and one, equal to one on
$[1-\eta,1+\xi]$, supported in $[1-2\eta,1+2\xi]$, with
the derivative bound above. Use $F_N$ on neutral columns.
In this note call a nonnegative error negligible when it is
$O_A(N^{-A})$ for every fixed $A>0$. Write $\mathfrak e_N$
for possibly different such bounds. All estimates are uniform
for fixed constants in (1). Energy (4) is still valid with
$N^{2p}$ in place of $C^2 h^{-2p}$. The part $r>1+\xi$
of every moment through $N/2$ costs at most
$C_1 N^{2p}\exp(-cN^{1/4})$, using the moment $N-2s$.
For the $o$ sector the part $r>1-\kappa h$ costs at most
$C_1 N^{2p} e^{-cNh}$ with $\kappa$ from tail §2.
It follows for $0\le l\le C\sqrt N$ that
$$
 \begin{aligned}
    \|\mathcal R_S^l M\|_w &\le 2\|M\|_w+\mathfrak e_N,\\
    \|(\mathcal R_0^l-F_N\mathcal R_0^l F_N) M\|_w
               &\le\mathfrak e_N\qquad(l\ge N^{1/4}).             \tag{2}
 \end{aligned}
$$
The subscript $0$ means neutral. Indeed $(1+\xi)^l\le2$
eventually, and for the second line the other omitted region
costs at most $N^p(1-\eta)^l$.

For any output space use the nonnegative form
$$
       d(M)^2=\langle M,(1-\mathcal R_S)_+ M\rangle_w
                                      +h\|M\|_w^2 .
$$
We need the following three estimates:
$$
 \begin{aligned}
 d(F_N M)&\le 2\sqrt h\|F_N M\|_w,\\
 d(\mathcal R_S^l M)&\le 2d(M)+\mathfrak e_N,\\
 d(B_1 M)&\le C_{B_1} d(M)+\mathfrak e_N.                            \tag{3}
 \end{aligned}
$$
Here $B_1$ is any fixed bounded matrix polynomial in spatial
links acting trivially on Fock space. These degrees and
coefficient sums are independent of the cutoff. The first
two estimates follow from the support and (2). In particular
$2\eta/h=2\beta N^{-1/8}\le C(\log N)N^{-1/8}\to0$, so the
first square is at most $(h+2\eta)\|F_N M\|_w^2$. For the last
work in the unrestricted space, keeping extra slots and
individual components. For one monomial use the constant
contraction of normalized fundamental columns in energy §2.
The signed form on the tensor before that contraction is
bounded by
$$
     \langle M,(1-\mathcal R_S)M\rangle_w+
          C h\langle M,\mathcal R_S M\rangle_w
$$
by the convolution comparison there. The negative part
on the tensor costs at most $\xi\|M\|_w^2+\mathfrak e_N$.
The positive part commutes with constant contractions, so
(3) follows from $\xi\le h$ and the triangle inequality.
Unprojected outputs are allowed throughout. On an invariant
output this computation agrees with the restriction, since
the projection commutes with the transfer.

## 2. One crossing and a common transition

An electric leaf as in [time (2)](wilson_electric_time_dec22.md)
has, apart from $1/4$ and sign, a single scaled imaginary
quaternion at a crossing. On the unrestricted space any
unscaled entry of this insertion, or of a product of two
such entries on that crossing, has a fixed expansion
$$
     \sum_{\alpha\ {\rm terms}} A_\alpha(U) B_\alpha(V),\qquad
     \sum_{\alpha\ {\rm terms}} A_\alpha(U) B_\alpha(U)=0 .          \tag{4}
$$
Indeed at coincident configurations every relative link is
identity. Allow additional fixed polynomial coefficients on
both spatial slices, resolving any internal finite indices.
In the composition between weighted columns replace
$\mathcal R_{\rm full}$ by $\mathcal R_{\rm full}-1$
between $A_\alpha$ and $B_\alpha$. This uses the unscaled
zero on the diagonal of (4), with all Fock factors in the
transfer itself. Applying Cauchy–Schwarz to each absolute
form $|1-r|$, using (3) and the negative-part estimate
at $1+\xi$, gives
$$
   \left|\sum_{\alpha\ {\rm terms}}
       \langle V_1,A_\alpha\mathcal R_{\rm full} B_\alpha M\rangle_w
   \right|\le C d(V_1)d(M)+\mathfrak e_N .                           \tag{5}
$$
This argument is on the **whole** crossing and needs no
commutation of the coefficient through a Gauss projection.
For covariant endpoint patterns, fix temporal gauge over
the whole bounded interval between its two invariant ends.
This yields the unrestricted interior expression of tail §1.

Let $E$ denote any one such electric endpoint interval,
from neutral to one adjoint, with all fixed unscaled paths
and its $1/\sqrt h$. For $M=F_N M_1$ or any neutral $M$
supported in the indicated larger band, (3)–(5) give
$$
 \begin{aligned}
 |\langle V_1,E M\rangle_w|
            &\le C d(V_1)\|M\|_w+\mathfrak e_N,\\
 \|E M\|_w &\le C\|M\|_w+\mathfrak e_N,\\
 \sum_{\substack{0\le k\le\lceil\beta^3\rceil\\
                       {\rm numbers\ of\ transitions}}}
     \|\mathcal R_o^{k/2} E M\|_w^2
            &\le C\|M\|_w^2+\mathfrak e_N .                         \tag{6}
 \end{aligned}
$$
The first inequality uses bounded pre- and post-factors
by (3), also on the adjoint of a product. For the second
take $V_1=E M$, which satisfies (1), and use
$d(V_1)\le\sqrt{1+h}\|V_1\|_w$. Solve the quadratic bound,
absorbing square roots of negligible errors. The same
two arguments hold for an unprojected output. To prove the
third take $V_1=f(r) E M$, where $f=\chi(r)/(1-r)$ and
$\chi$ is one on $[1/2,1-\kappa h]$, zero outside
$[1/3,1-\kappa h/2]$ and smoothly scaled as in tail §3.
Then
$$
        d(V_1)^2\le(1+2/\kappa)\langle V_1,E M\rangle_w .
$$
The first bound in (6) now bounds the right side by
$C\|M\|_w^2+\mathfrak e_N$. Sum the geometric series on
$[1/2,1-\kappa h]$. Below it use twice the squared second
bound, and above it the adjoint estimate after (1).
The same estimates apply when time order is reversed.

Consider next a fixed bounded interval with two markers and
neutral ends. Between neutral $M,V_1$ on the larger band the
absolute value of its pairing is at most
$$
                        C\|M\|_w\|V_1\|_w+\mathfrak e_N .           \tag{7}
$$
For a common transition use (5) once with the full factor
$1/h$ and (3) twice. For different transitions split the
polynomial at any intermediate slice, allowing both multipliers
on that slice. Separate the finite contraction indices there.
Apply the second line of (6) with unrestricted output in each
direction up to that slice, using (2),(3) for the remaining
bounded number of steps or multiplications. This includes
overlapping endpoint paths. It would be incorrect to count
two independent transfer steps at the common transition.

## 3. The sum through the charged interval

Fix the two electric planes, the spatial offsets and a time
$t$. Vary the other time $t+n$, where $0\le n\le A_N$ and
$A_N=\lceil\beta^3\rceil$. Use the finite endpoint patterns
of time §2. Include the scalar product divided by three and
the common vertical transport. Write $Q_n$ for the resulting
neutral interval operation, centered at the outer two slices
$t-L,t+n+L$ with the same fixed padding as in that proof.
Thus it has length $2L+n$ and acts with that negative power
of $\Lambda$ on the right. For fixed $n<2L$ read both
insertions together. At $n\ge2L$ the operation is
$E_1^\dagger\mathcal R_o^{n-2L}E_2/3$ with the orientation
signs already in its two endpoints. Here the adjoint denotes
the weighted adjoint as in §1.

For arbitrary coefficients $|c_n|\le1$, including zeros,
put
$$
       Q=\sum_{\substack{0\le n\le A_N\\{\rm time\ lags}}} c_n Q_n,
       \qquad
       \mu=\sum_{\substack{0\le n\le A_N\\{\rm time\ lags}}}
                     c_n P^{\rm cl}_{0i,0j'}(-n,x-y).
$$
Then for columns satisfying (1),
$$
 \boxed{\begin{aligned}
       \|F_N Q F_N M\|_w &\le C\|F_N M\|_w+\mathfrak e_N,\\
       \|F_N Q 1-\mu\,1\|_w&\longrightarrow0 .
 \end{aligned}}                                                      \tag{8}
$$
For the first bound take a neutral test $V_1$ supported in
the larger band and pair against $Q F_N M$. Both inputs
$V_1,F_N M$ in (7) are thus supported in the larger band,
including when $V_1=F_N^2 Q F_N M$. Sum (7) at bounded
lags. At larger lags use Cauchy–Schwarz with half
the adjoint gap on each side and the last line of (6).
Split into finitely many repeated endpoint types before
using (6). The bound is $C\|V_1\|_w\|F_N M\|_w+\mathfrak e_N$.
Set $V_1=F_N^2 Q F_N M$ and solve as before. All the columns
used satisfy (1) by §1.

For the second line take input $1$. The preceding estimate
for the part $n>K$ has a constant tending to zero as first
$N$ and then $K$ tend to infinity. Indeed on the identity
side we have the weighted tail (3) of the tail proof via
time (3), so the geometric-series argument of time §3
bounds the sum of **squared** norms on this side with a
vanishing tail. The test side still uses (6). The same
choice of $V_1$ with just this part of $Q$ bounds the norm.
The scalar tail tends to zero by time (1).

For each remaining fixed lag subtract its free scalar
$\mu_n=P^{\rm cl}_{0i,0j'}(-n,x-y)$ from $Q_n 1$.
Equation (2) of the tail proof applies now with a **neutral**
gap to the resulting column, using the ordinary transfer
of the same length for the scalar subtraction. Its fixed
moment limit is the two reflected, centered local polynomials
in the patch theorem. The separate free means vanish by
subtraction. Every other Wick term has a cross contraction
vanishing with gap length. The same order of limits as for
tail (1) shows $\|F_N(Q_n 1-\mu_n1)\|_w\to0$ since
$\eta\to0$. This includes overlapping positions. It proves
(8) uniformly over the coefficients. In particular no gap for
neutral physical states was assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
