# Wave normalization on the thermal mesh and restoration of the two short moments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16, C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [lifts](overlap_occupied_lifts_dec24.md) through
**21fb5b7b2f64e96e3f540c2bf15c1433dd884f17** and
[November (120.1)–(120.7)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We keep components (1), including its complex range.
Require the two short cancellations of inherited §1
on the incoming regular terms, and the path and
tensor transformation laws of lifts §§1–2 on the
whole input, including its exceptional terms. For
complex parameters impose their complex linear
extensions from real data. Use $M$ for the
accumulated width on output.

## 1. Finite tests

Choose a reference side $n_0$ divisible by four and
large enough that $2\pi/n_0\le e^{-L}$ and all
geometric minimum sides hold. For additional volumes
one can use odd multiples of that side. At level $s$
the side is $n=n_0 m L^s$, $m$ odd. Use
$$
                   q_f=\pi/n_0,\qquad q_g=2\pi/n_0 .
$$
Then $\pm q_f e_0$ are physical fermion momenta
and $\pm q_g e_0$ periodic gauge momenta on
every one of these tori. Here $e_0$ denotes the
time axis. One frequency cannot belong to both
time meshes on the same one-site lattice.

At identity use the two-leg sum of the whole
regular array $E'$. At fixed first slot take the
centered representative $d$ of each second-slot
displacement, stripping the spin sign of that lift.
At ties share equally with the sign of each lift.
Use its Fourier polynomial between the factors
$1-P_M(p)$ and $P_M(p)$ as in lifts §3 and call
the result $P_{E'}(p)$. The signed continuation
agrees with the actual kernel on the antiperiodic
mesh. Define
$$
 W_{q_f}(E')=\frac{2}{3}\operatorname{Tr}\left[
 (T_0^\dagger\otimes1)
     \frac{P_{E'}(q_f e_0)-P_{E'}(-q_f e_0)}{2q_f}\right].           \tag{1}
$$
The trace is over spin and adjoint color. The factor
is the inverse of $3\operatorname{Tr}T_0^\dagger T_0$.
Quaternionic reality makes this reading real for
physical inputs, since conjugation relates the two
momenta and negates $T_0$. Formula (1) is also its
complex linear continuation.

At cover exponent $A\ge1$ the two readings satisfy
$$
 \begin{aligned}
 |W_{q_f}(E')|+|J_{<}(E')|&\le C_w\|E'\|_A/h^2,\\
 |W_{q_f}(E')-J_{<}(E')|
   &\le C_w(q_f+e^{-A m_L})\|E'\|_A/h^2.                            \tag{2}
 \end{aligned}
$$
Indeed the first two derivatives of the free band
are bounded independently of $M$ by bands §2.
For a pair with anchor $o$ each centered displacement
satisfies $|d|_1\le 8d_o(I)$. Average the row over
all choices of its first site before using the
triangle inequality as in inherited §4. Hence
the first and second derivatives of each projected
sum cost its corresponding two position moments.
Use Taylor to first order on the short patches.
On the long ones subtract the value at zero in
both terms of (1) and bound by a first derivative
with the saved exponential. There is no inverse
mesh loss.

## 2. Isolating a whole free stencil

The trial multiplier on the output ket in integrand
§1 is the scalar $e^{z\,\dim G_+/2}$ times the
exterior action of $e^{-z A_0}$,
$A_0=P_+-1/2$. At flat arguments the zero-wave
output has graph zero. With $H=P_M$ at these
arguments, the response of its graph is
$$
 D(p)=-(1-P_M(p))P_+P_M(p).                                        \tag{3}
$$
Indeed take the ratio of the complementary and
occupied blocks of $e^{-z A_0}H$ and differentiate
at zero. The scalar logarithm has derivative
$\dim G_+/2-\operatorname{Tr}(H A_0 H)$ there.
In particular its absolute size per site is bounded.
For the smooth column (bands (4)) we have
$$
       D(0)=0,\qquad
       \partial_\mu D(0)=-P_+\partial_\mu P_M(0)P_-=-T_\mu .
$$
Write $\mathcal D$ for the two-leg array obtained
from the cover Fourier coefficients of (3), with
the actual spin sign, the average adjoint path
on coordinate orders and the good predicate on
that path. Average the two choices of endpoint
anchor. Carry the entire path indicator and its
anchor under an exchange of particle and hole,
also for the nearest-neighbor copies in §3.
Throughout use lifts §2's average of a whole
additive comparison and all its corrections if
its original placement used the first slot,
including the aligned sum of inherited §4.
An exchanged placement uses the transformed
old anchor and chart; it has the same estimate
by interchanging the two end bounds. Include the
whole path even at winding lengths. The free
strip gives
$$
 \|\mathcal D\|_A\le C_A h^2,\qquad
        |W_{q_f}(\mathcal D)+1|\le C q_f .                          \tag{4}
$$
For the first bound a path of length $l$ has
cover at most $C(1+l/b)$ and the six normalized
derivatives of its transporter cost at most
$C(1+l)^{18}$ by the product rule. The second
bound follows on the physical mesh directly:
the signs periodize the full symbol (3), and
the band projection does not alter it.
This stencil has the prescribed reflection
law. Indeed a band exchange sends $P_M$ to
$1-P'_M$, $P_+$ to $P_-$ and the matrix to
the negative of the transformed adjoint.
Using $(1-P'_M)P'_M=0$ returns (3).
All constants in (2),(4) can be fixed before
choosing $L,h$ with the stated delay.

Let $E'(z)$ be the regular family before
any short normalization. We choose a common
representation satisfying, on $|z|\le g$,
$$
 \begin{aligned}
 \|E'(0)\|_A&\le C_A w(x)/L,\\
 \|E'(z)-E'(0)-z\mathcal D\|_A&\le p g |z|.                          \tag{5}
 \end{aligned}
$$
Each difference here uses a common list of labels,
with zeros included. The first estimate is
inherited (1) and generated (1). To prove the
second, before integration extract the additional
total scalar
$$
        \log\lambda_z(1,1)-\log\lambda_0(1,1)
$$
from the trace expansions at identity. Subtract
these flat contributions individually, retaining
their original root and path conventions. Also
take the linear matrix (3) outside the integral,
first as an **unmasked** transported coefficient
on the raw output links. The exterior output
exponential is commutative and the coefficient
uses no integration variable. On giving it its
path indicators, attach $z$ times the missing
terms on failed predicates with the positive
sign. Their hit is at most $C_A h^2|z|$ times
a fixed power of $1+b$. Use components §5.

We detail why the remaining wave insertion gains
a factor $g$. In the local expansion of the
linear-in-$z$ graph difference, subtract the
flat value of each summand with the fixed
endpoint transport of (3) using lifts §2.
At a given displacement these subtractions sum
to the full free stencil. To use cover entries
one may expand the free response in auxiliary
cell coordinates at real momentum, including
the Fourier coefficients of both free inverse
and end kernels. The free $Y_0$ is zero for
every momentum by the alias identity. Applying
the wave on output therefore gives (3) before
periodization. The first-order term of any
curvature correction is zero here in flat
**link** arguments, since the wave does not
change the incoming rows. All subtractions can
thus use the same lifted displacement as the
original summand. The added paths obey its
connected estimate at a smaller rate.
This construction gives exact additive
identities on the intact sector.

On the short protected rectangles of components
§3 the remaining linear insertions now vanish
at identity. The first argument variation,
its profile and all six normalized derivatives
give the hit $p g|z|$ by the unscaled degree-one
estimate there. The higher wave terms cost
$p|z|^2$ by the common analytic disk at
fixed $L$. This bound is uniform for the
six differentiated versions on those rectangles:
differentiate the inverses first in the link
arguments, then use the smaller wave disk for
the Taylor remainder. Long lengths cost
$C_{L,h}e^{-c_L b}|z|$. A failed short
replacement lies in a seed product. For a
difference on that product use the entire
bounded exponential at both waves and
differentiate in $z$ along the segment,
leaving a factor $|z|$. The extra root and
kernel costs are absorbed by (3) of components.

The wave also changes the open, contracted
and comparison word maps. To estimate this
part one can let their wave vary separately
from the additive exponent. On a fixed small
disk depending on $L$, the decoration estimates
of components §4 still hold with a fixed increase
per slot: decrease the disk so the open bound
at zero increases at most by a factor of two
and enlarge $b_L$ for contractions. This follows
from the analytic inverse sums, or from curved
transfer with the wave cap. Each nonconstant
occurrence here has an incoming coefficient
or a seed. Thus its connected sum has bound
$pg$ on this separate disk. Use Cauchy on
each majorized label and sum, for a change
at most $pg|z|$. This argument does not
enlarge the disk of the additive exponent.
The marked additive insertions above also
cost $pg|z|$ after both tree estimates:
multiply their positive majorants up to
the convergence threshold as in components
§5 and undo at least one such multiplier.
For the seed case the reserve of (3) pays
that multiplier. All representations at
$z=0$ can keep their already proved
cancellations by splitting off precisely
the difference with the zero-wave terms
at fixed tests. This proves (5).
The estimates remain valid for complex
inputs and the flagged hits keep a reduced
exponential rate.

## 3. The fit and its exact short normalization

Choose a fixed sufficiently large exponent $A$
for (5), including all reserves for the subsequent
mask and scalar operations. One may use any
of the fixed finite list of components §1.
Increase $L$ so $L\ge A m_L$ and $Cq_f\le1/32$
in (4). With $C_A\ge1$ covering (5), set
$$
                   r_z=32 C_w C_A w(x)/(L h^2).
$$
Increase $C_w$ to at least one. After delay
$r_z<g/2$. On this disk (2), (4) and (5)
give
$$
  |z+W_{q_f}(E'(z))|
       \le r_z/32+(Cq_f+C_w p g/h^2)|z|
       \le 3 r_z/32 .
$$
The map on the left before taking absolute
value is holomorphic. Its derivative in the
closed half-disk has modulus at most $3/16$
by Cauchy. Iteration from zero has a unique
fixed point there. The geometric convergence
is uniform on the input lines of components
(1); the solution is holomorphic there and
real for the physical data. At that value
$$
   W_{q_f}(E'(z))=0,\qquad
   h^2|z|+\|E'(z)\|_A\le C'_A w(x)/L.                                \tag{6}
$$
For the norm bound use (4),(5), so $C'_A$
is fixed before $L,h$.

Write $Z=J_{<}(E'(z))$. By (2),
$h^2|Z|\le2 C_w e^{-A m_L}\|E'(z)\|_A$.
Use the nearest-neighbor two-leg stencil
with free symbol
$$
                -\sum_{\substack{\mu\\\mathrm{axes}}}
                         T_\mu\sin p_\mu
$$
times the color identity, with its covariant
adjoint link and the signed time convention.
In position space its coefficients on forward
and backward edges are $-P_+\gamma_\mu P_-/4$
and $P_+\gamma_\mu P_-/4$. They obey the
improper transformation of lifts §1 by
the exchanged chiralities and reversal of
the edge upon taking the adjoint. The value
at zero is zero and the derivative of the
projected symbol is $-T_\mu$, including the
band derivatives since the central matrix
vanishes there. Use $Z$ times this stencil
on a short support and its negative on a
support containing it with cover number
exactly $m_L$. To reach this number extend
the support one nearest neighbor at a time
until it would fill the torus. One extra
ball suffices per addition and the whole
torus requires at least $m_L$ by the side
condition. Stop at the first equality.
Average the finitely many signed images and
translate the prescription. The diameter
is at most $(2b+1)m_L$, and both copies
have the same anchor and the same slot and
link positions. Their total norm costs
$C_A h^2 e^{A m_L}|Z|\le C'_A\|E'(z)\|_A$.
All constants in this last estimate are
independent of $L,h$.

Give the two copies their own good
indicators. Put the negative of their net
masked sum into the exceptional exponential.
Every nonzero term there sees a flag in the
larger support and has the same bounded
link stencil. The indicated cover reserve
and components §5 pay its hit and preserve
the flagged estimate. The full two-leg
kernel at identity, and hence (1), is
unchanged. The short value and all its first
projected derivatives are now zero by lifts
(1). This redistribution has no scalar
entry. The wave multiplier used to integrate
a word remains the one fixed by (6) for the
unmarked density.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
