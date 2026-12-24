# Information on the actual layer and on a physical resolvent

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C18, C14.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the pressure and count](overlap_joint_pressure_dec24.md)
and [the two cuts](overlap_joint_cut_dec24.md) through
**7fcf3ec01049a0be678347e5d2db6771af9f03e4**.
Keep all periods there and the positive mass interval
$e^{-B\beta}\le m\le e^{-b_0\beta}$ with
$t=m/\sqrt{1-m^2}$. Use
$$
 L=\lceil\beta\ell^2\rceil,\quad
 d=\lceil C_1\beta/s\rceil,\quad
 \delta=\ell^K\beta^{-1/25},\quad
 \eta=\beta^{-56/25}
$$
where $K$ is any sufficiently large fixed exponent in
pressure (1). These costs per transverse line will enter
[the length sum](overlap_thermal_probe_chain_dec24.md).

## 1. Two readings of a slab

For an axial slab $X$ of $L+1$ slices take its internal
axial links and transverse links on the interior slices.
Write $d_m(X)$ for the divergence of the actual conditional
from the pure gauge conditional given the complement, averaged
under the actual measure. Then
$$
                      \boxed{d_m(X)\le C N^3\delta .}               \tag{1}
$$
Take $\lfloor N/(32d)\rfloor$ copies of $X$ spaced by $16d$,
with complete exterior $W$. Given $W$ their pure law is the
product of its marginals. For a copy $X_i$ use $X_{-i}$
for the other copies. By [conditional summation (3)](overlap_thermal_probe_entropy_dec24.md),
$$
 \sum_{\substack{i\\\mathrm{copies}}} d_m(X_i)
 \le D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})+
         \sum_{\substack{i\\\mathrm{copies}}} I_m(X_i:X_{-i}\mid W).
$$
Indeed the first term bounds the sum of the conditional
marginal divergences from the pure factors. Adding all
other copies to the conditioning gives exactly the
information terms. Enlarge each slab on both sides by
$d$ and use length-$d$ buffers next to this enlargement.
The remaining slabs have distance at least $d/4$ from
the buffers also across the seam. By cuts (3), pressure
(1) and signed translation,
$$
 N^{-3}d_m(X)\le C\left(d\ell^K\beta^{-9/5}+\eta\right)
                 \le C'\delta,\qquad 1+19/25-9/5=-1/25 .
$$
Keeping the full determinant price for each slab separately
would lose the division by the number of copies here.

For any two actual fields $U,U'$ coupled with the same
exterior of this slab, and both of marginal law $\mathbb P_m$,
$$
 \boxed{\displaystyle
 \mathbb E\|B_t(U)-B_t(U')\|_{\rm HS}^2\le C N^3\eta .}             \tag{2}
$$
Use $E_1$ equal to the enlarged slab, $I$ the two buffers,
$E_2$ the remaining interval. Here $X_1=X$ and $X_2$ is
empty. Restricting to $E_2$ on both sides costs in squared
Hilbert–Schmidt norm at most
$$
 2\operatorname{Tr}\big[(1-E_2)B_t^2(1-E_2)\big]
 \le 2\operatorname{Tr}\big[(1-E_2)B_t(1-E_2)\big].
$$
The expected cost is at most
$C N^3d\beta^{-4-2\epsilon}\le C'N^3\eta$
by pressure (2). On $E_2$ use cuts (1)–(2) and the
[exterior inverse identity](overlap_thermal_probe_outside_dec24.md),
$$
 \begin{aligned}
 E_2 B_t E_2
   &=t^2 L_2^{-1}
    +t^2 L_2^{-1}F_0^\dagger
        (L_1-F_0 L_2^{-1} F_0^\dagger)^{-1}F_0 L_2^{-1}
       +E,\\
 \|E\|+N^{-3}\|E\|_1&\le C e^{-C_3\beta}.
 \end{aligned}
$$
The first term is common. The second is positive of norm
at most two and rank at most $\operatorname{rank} F_0$.
For the last term use $\|E\|_{\rm HS}^2\le\|E\|\|E\|_1$.
The result follows by the squared triangle inequality.
In particular an auxiliary centered circular complex Gaussian
of covariance $2\,1+B_t$ has conditional information at most
$C N^3\eta$ about the slab given its exterior. Take conditionally
independent copies of the slab, compare their Gaussian laws
using [one passage §1](overlap_thermal_probe_passage_dec24.md)
and apply convexity in the reference. This is a test of
$B_t$ inside the law with its original determinant.

## 2. The product reference on a single line

Use either parity of the transverse coordinate sum. At a
window of $L$ consecutive axial bonds on each such line the
pure conditional given the other links factors over all
these bonds. The divergence of the corresponding actual
conditional from this product is bounded by (1), by
conditioning further inside the slab and discarding the
marginal cost. We also need a bound for its projection on
each ordered product relative to Haar.

Write $E_f=1-\operatorname{Tr}(U_f)/2$ for a face deficit,
$s_*=1-\cos(4\arcsin(1/480))$ and $s_f=s_*-E_f$. For each
fixed $0<\tau<s_*$,
$$
 \boxed{\displaystyle
 \mathbb E_m\left[\mathbf1_{\{E_f\ge\tau\}}(\beta+1/s_f)\right]
                       \le C_\tau\ell^K\beta^{-9/5}.}              \tag{3}
$$
To check volume uniformity use [geometric replacement (1)](overlap_energy_replacement_dec23.md)
at its fixed tile length, independent of $N,\beta$. In
[inverse margin (4),(6)](overlap_exponential_collar_dec23.md)
set the auxiliary mass to one, so both Pfaffians equal one.
The constants per resampled bond for the coordinate boxes
and lower collar bound are then fixed. The energy saving
$3\beta E_M/8\ge c_\tau\beta |M|$ absorbs the
$\exp(C_\tau |M|)$ choices. Induction on distinct tested
faces as in (6) there thus applies on every sufficiently
large torus without the pressure comparison of that paper.
In particular for some $c,c'>0$ the pure log moment of
$$
 c\sum_{\substack{f:E_f\ge\tau\\\mathrm{faces}}}
                  (\beta+1/s_f)
$$
is bounded by $6V e^{-c'\beta}$. Expand the product over
face subsets as in inverse margin (2). The entropy inequality
with pressure (1) bounds the actual mean by this log moment
plus $CV\ell^K\beta^{-9/5}$. Truncate first if needed.
Translation in each orientation proves (3).

Let $q_i$ be the pure product density on one line relative
to probability Haar, at fixed exterior. The [single-window
estimate §2](overlap_thermal_probe_chain_dec24.md) uses only
the local six staples and probability Haar. On the event
that at least half the bonds pass its test,
$\|q_i-1\|_\infty\le C\beta^{3/2}e^{-cL/\beta}$.
The complement has probability at most
$C\ell^K\beta^{-14/5}$ by (3) and counting failures, since
a failed test requires a face of fixed positive deficit.
On it, convolution bounded by the first bond's supremum
and the same first-bond ball estimate give
$$
 \log\|q_i\|_\infty\le C\left(1+\beta+
   \sum_{\substack{f\ \mathrm{at\ the\ first\ bond}\\ E_f\ge\tau}}
                             1/s_f\right).
$$
Its expectation on the complement is bounded by
$C\ell^K\beta^{-9/5}$. The log cost is evaluated under
the actual law even though the conditional reference uses
only exterior staples. With the product of the pure factors
as intermediate reference this proves the initial divergence
bound of [binary lengths (2)](overlap_thermal_probe_chain_dec24.md)
with the present $\delta$. At each finite cutoff joint
divergence is finite since $m>0$ and the face estimate
is integrable.

## 3. Two uses of the extra information

For the prescribed unpaired passage in
[one passage (1)](overlap_thermal_probe_passage_dec24.md)
take the two transported columns $v,w$ of counting norm
at most one. One traverses the specified window once on
every path and the other misses it. At most $q$ lines
in its slab meet the axial bonds of each path. Then
$$
        \boxed{|\mathbb E_m\langle v,B_t w\rangle|
                   \le C(1+q)\sqrt{\delta}.}                        \tag{4}
$$
Here the auxiliary Gaussian in (2) costs at most $C N^3\eta$
also when only the parity windows are changed, since the
coupling agrees off the slab. By (1) the total divergence
relative to the pure factors after revealing that Gaussian
is at most $C N^3(\delta+\eta)$. Use the random priorities
and Legendre evaluation of one passage §§2–3. The integrated
conditional divergence per line is at most $C\delta$ by
transverse translation. The squared expectation difference
for the two completions is bounded by the conditional
divergence times a constant by the fourth Gaussian moments.
At most $2q$ Bernoulli choices occur per pair of sites, so
the endpoint costs at most $(2q+1)^2$ on the squared bound.
In the remaining completion only the specified line is
replaced, leaving $B_t$ on the original links. Its product
has the pure mean just bounded in §2. This proves (4).

For the binary list of windows of
[binary lengths §1](overlap_thermal_probe_chain_dec24.md)
take spacing $16d$, number $2^k$ with $16d\,2^k\le N/4$
and **no probes**. Write $\overline v_h$ for its mean
squared conditional variation distance from Haar at height
$h$, with the full exterior and earlier lines revealed
in the prescribed fixed order. Then
$$
               \boxed{\displaystyle
 \sum_{\substack{0\le h\le k\\\mathrm{heights}}}\overline v_h
                 \le C(\delta+(k+1)\eta).}                         \tag{5}
$$
Indeed (3) and (1) give the initial bound at the common
conditioning in binary lengths §2. For each contiguous
block use cuts (3) on that block and all remaining windows
as in binary lengths (3). After the chain rule over
transverse lines this costs at most $C\eta$ per height
in [rotation loss (3)](overlap_thermal_probe_rotation_dec24.md).
Adding the unused windows to the conditioning costs at
most $C\eta$ per height once more by binary lengths §4.
The sum follows. Only $k\le C\beta$ will be needed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
