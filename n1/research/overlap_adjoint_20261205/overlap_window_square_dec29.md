# The exact loss in the one-ended gluino pole

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use the regulator, common increasing schedule and order of limits in
[Window §1](overlap_window_diagonal_dec28.md). The incoming fermion
averages at the step $j+1\to j$ number $J_{j+1}-1$. We keep the
four antiperiodic spin signs and the original massless adjoint
$SU(2)$ Majorana integral. This calculation concerns its cover
Taylor coefficients. It uses the stated analytic hypotheses of
[November §§7–16, 118–120 and 122.2](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
in the following inputs.

* [Chain (4)](overlap_occupied_chain_dec24.md),
  [Tree §§1, 4](overlap_window_tree_dec25.md),
  [Pole (2)–(5)](overlap_window_pole_dec25.md).
* [Elimination (3), (5), (8)–(9)](overlap_window_step_dec25.md),
  [Running §§2–4](overlap_order_running_dec26.md).
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md),
  [Spin history §§1–4](overlap_schedule_bands_dec26.md).
* [Green §3](overlap_deletion_green_dec28.md),
  [Tangent §§1–2](overlap_window_tangent_dec28.md),
  [Isometry (4)–(5)](overlap_window_isometry_dec28.md),
  [Mesh §§1, 3](overlap_deletion_wave_dec28.md).

## 1. The test on a whole finer history

Fix $j<N$. Put the coarse field at zero and vary the fine field
in **one** conditional direction $Z$ of Elimination (3), with
unit covariance. Use the actual stationary lift at every finer
step. Write $a^{(N)}$ for the resulting
linear link variation at the microscopic level. The quadratic
lift is included when computing second derivatives. Use
$M=M_{j,N}$, the product of the length ratios on this interval.
Write $S$ for the product of the original rectangular rows
without waves, in counting norm. It is real and spin blind.
Let $K$ here be the **bare** centered pair with the right charge
matrix removed. The output pair with uniform mass parameter
$\mu$ is, through degree two,
$$
                  S K(\mu/M) S^\dagger .                            \tag{1}
$$
Indeed each application of Chain (4) moves both source slots
to the input. The stationary pair of Tree §1 starts with the
actual signed mass, takes the sum over all children with one
inverse length ratio per step, and transfers each open slot.
The stationary graph agrees through both derivatives. Iteration
gives (1), also at order one in $\mu$. In the conditional
expectation of the quadratic change the scalar of the ket
drops out. Its constant cancels, its first variation is a
color-invariant linear functional on adjoint links and is zero,
and its second variation cancels against the denominator.

Use unit plane-wave columns $u_p$ on the output with all twelve
spin and color inputs, $p=t e_0$, $t>0$. The subscript 2 means
the homogeneous quadratic coefficient including its Taylor
divisor. Brackets in this note contract $Z$ at unit covariance.
For this step write $u_j$ for the conditional mass-minus-kinetic
test of Pole (4) on (1). Thus it is the number multiplying
$\beta_{j+1}^{-1}$ in Running (6), before adding the difference
of local tests. This identification also follows directly from
Elimination (8). Only the uncorrected tree is varied, and a wave
has zero mass-minus-kinetic test. Equivalently with $J_p=\mathrm i
t\gamma_0/2$ and $\mathrm{tr}$ the trace divided by twelve,
$$
\begin{aligned}
 2b_{X,j}&=\lim_{t\downarrow0}\Re\mathrm{tr}
  \left\langle [u_p^\dagger S K S^\dagger u_p J_p]_2\right\rangle,\\
 u_j+2b_{X,j}
 &=\lim_{t\downarrow0}\frac{t^2}{4}\Re\mathrm{tr}
   \left\langle [u_p^\dagger\partial_\mu
     (S K(\mu/M) S^\dagger)|_{\mu=0} u_p]_2\right\rangle .          \tag{2}
\end{aligned}
$$
The first line is the original two-ended wave reading. The limits
exist by the fixed-output calculation of Elimination §4 and Mesh §3.
The first term alone there has at most two external poles after
one mass derivative in the averaged response, by Pole (4) and
the finite kinetic reading. The real parts of each trace in (2)
give the same result on either Weyl block with divisor six.
A reflection in a spatial axis exchanges the blocks, preserves
the axis of $p$ and the signed mass, and intertwines the two
covariances. A reflected tree slice gives the same reading
after root fixing. Equivalently one can take the average of
the reflected placements as in [Transport §1](overlap_charged_transport_dec25.md).
The traces are in the cover limit. This use of the axis does
not require an axis mode on a four-sign physical mesh.

Now change only the measured left end. At each level take a
probability average of two-jet rows whose product with their
adjoint is $L^{-1}1$ at ratio $L$, also through both orders.
Use independent sampling between levels, with the **same** links
and stationary lifts on all samples. Write $T$ for a sampled
product without waves, $\mathrm{Av}$ for its sample average.
Assume the flat sampled rows are the original one-box rows with
the remaining offsets and path order sampled as in
[Interval §2](overlap_window_interval_dec28.md). The only
requirements on the new jets here are finite range or exponential
summability at fixed history, translation covariance of the
average, the two endpoint laws and preservation of chirality.
Use the normalized trace on either measured Weyl block $\sigma$
in
$$
 \delta_j=\lim_{t\downarrow0}\Re\mathrm{tr}_{\sigma}
 \left\langle [u_p^\dagger(\mathrm{Av}\,T-S)
                       K S^\dagger u_p J_p]_2\right\rangle .
                                                                    \tag{3}
$$
When only the bottom row changes this is Isometry (4).
A change of any of the finer stationary jets must also be
included in (3). There is no transposition of a spin-dependent
matrix through the charge.

## 2. A finite identity

On the signed auxiliary tori the flat inverse exists. For real
link arguments in the germ at zero, $K=D^{-1}-1$ obeys
$K^\dagger=-K$, by $D+D^\dagger=2D^\dagger D$. At the bare
level the insertion is $-X^T C X/2$ with the signs of Tree.
In Pole (2) it adds the mass times the right-hand block to
the left-hand block. Differentiating that equation gives
$\partial_\mu K(\mu/M)|_0=-K^2/M=K^\dagger K/M$ at **every**
link argument in this germ. This differentiation would require
an extra mass vertex on a general intermediate band.

For the column inner product use counting measure and the
normalized trace on the input block. Define
$$
    F=K S^\dagger u_p J_p/\sqrt M,\qquad
    V=\sqrt M\,T^\dagger u_p .
$$
Since $T T^\dagger=1/M$ on each sample, expansion of the norm
gives the identity
$$
\begin{aligned}
 \mathrm{Av}\,\|F-V\|^2
  &=1+\frac{t^2}{4}\mathrm{tr}_{-\sigma}
     \big(u_p^\dagger\partial_\mu(S K(\mu/M) S^\dagger)|_0 u_p\big)\\
  &\quad-2\Re\mathrm{tr}_\sigma
       \big(u_p^\dagger(\mathrm{Av}\,T)K S^\dagger u_p J_p\big).
                                                                    \tag{4}
\end{aligned}
$$
Here $J_p$ switches the input block, so the mass trace is on
$-\sigma$. This identity holds for Taylor coefficients on
each finite mesh. No Gaussian independence of the two ends
was used. The factors $\sqrt M$ in (4) cancel in the mixed
term. The physical rows are unchanged.

## 3. Taking the two limits

Let $v_p$ be the normalized fine principal wave of momentum
$p/M$ with the same amplitudes as $u_p$. The zero-field
sampled adjoint copies the coarse amplitude with the exact
spin sign at each wrap. Thus $V_0=v_p+O_M(t)$ in norm.
The average of $V_0$ equals $\sqrt M\,S_0^\dagger u_p$.
On the principal alias its scalar tends to one. Each other
alias encounters a nonprincipal box at some step, so its
coefficient vanishes at least to fourth order. On the axis
the free bare pair is odd, with
$K_0(p/M)=-2\mathrm i M\gamma_0/t+O_M(t)$, by the free
sine formula of [Bands §1](overlap_occupied_bands_dec24.md).
It follows that
$$
   \|F_0-\mathrm{Av}\,V_0\|\le C_M t^2,\qquad
   \mathrm{Av}\,\|F_0-V_0\|^2\le C_M t^2 .                         \tag{5}
$$
The constants for this limit may use the whole fixed finite
history. The bound of order two in the first estimate is
important when the quadratic change of $K$ has two external
poles.

We give details about the quadratic average and the linear
mean square. First let the matched auxiliary sides tend to
infinity with the external momentum tending to a fixed
nonzero $p$. One may use a time spin sign here. For the
linear response use $K_1=-D_0^{-1}D_1D_0^{-1}$ and for the
quadratic response use
$$
 K_2=D_0^{-1}D_1D_0^{-1}D_1D_0^{-1}
                  -D_0^{-1}D_2D_0^{-1}.
$$
The link derivatives include the lifts. On each folded fiber
the link vertices, lift coefficients, unit covariance and the
derivatives of the rows are bounded for this fixed history.
In the contraction the two link momenta are opposite modulo
the output cell zone. At most two outer propagators cost
$C_M/t$ each, and an inner propagator costs at most
$C_M(1+|p+k|^{-1})$ at cell momentum $k$, using periodic
distance. Folded aliases give finitely many terms. The same
bound applies when an end derivative leaves only one outer
propagator. A quadratic vertex needs no internal pole.
After multiplication by $J_p$ this proves
$\|\langle F_2\rangle\|\le C_M/t$. Also
$\mathrm{Av}\langle\|V_2\|\rangle\le C_M$ by the two
kernel sums and Gaussian fourth moments. The two mixed terms
of the quadratic coefficient of the norm in (4) with
$F_0-V_0$ therefore tend to zero by (5). In the $F_2$ term
the sample average can be taken first, since $F$ has the
original averaged right end.

For $F_1$ the term with $S_1^\dagger$ has a factor $t$ and
one shifted pole. Its square has integral bounded by $C_M t^2$.
The nonprincipal input aliases of $S_0^\dagger$ have the
fourth-order zero and bounded incoming propagator. The
principal input gives precisely the bare response of Green
§3 on the linear lift, since
$D_0^{-1}(p/M)J_p/M\to1$. In the momentum integral its
squared norm is dominated away from the pole by the square
of the preceding shifted-pole bound. Near the pole the
integral in a ball of radius $r$ is at most $C_M r^2$.
On matched finite meshes the translated momentum is thermal.
A shell of radius $r$ meeting the pole neighborhood has at
most $C(nr)^4$ points at side $n$ for $r\ge c/n$ and none
below the first thermal distance. This gives the same bound,
with the usual dyadic subdivision. Off a fixed ball use
Riemann convergence and then continuity in $p$. These
arguments also justify the integrals for $F_2$ above.
Consequently the difference of the linear columns converges
in the mean-square calculation to the difference between

* the bare open response $G_N$ on the lifted fluctuation, and
* the first variation of the sampled adjoint on a constant
  amplitude, with the copy factors of $V$.

In position space both are read in the normalized mean
square per fine site. Denote this norm, including the unit
Gaussian and the sample average, by $\|\cdot\|_c$ as in
Tangent §3. Write $V_1(0)$ for the second reading, with
the site-independent amplitude taken before normalization
of the counting wave. Taking the quadratic coefficient
of (4), (2) and (3) now gives
$$
 \boxed{\displaystyle
      u_j-2(b_{X,j}+\delta_j)
             =\|G_N(a^{(N)})-V_1(0)\|_c^2 .}                      \tag{6}
$$
In particular (3) exists. The numerical factor on the left
uses the mass reading $u_j+2b_{X,j}$ and the one-ended
kinetic reading $2b_{X,j}+\delta_j$. No asymptotic
coefficient of $\log L$ has been substituted for either.

## 4. Which derivative the measured row must have

Use the bare Green response on **each** lattice in lattice
units as a function of its link argument. On intermediate
lattices this is just a choice of target for the derivative.
Let $a^{(i)}$ be the linear link variation on level $i$,
with $a^{(j)}=0$. At a sampled child $x$ of $y$ in the step
$i+1\to i$ the target for the derivative of the sampled
adjoint on the constant column is
$$
       G_{i+1}(a^{(i+1)})_x-G_i(a^{(i)})_y .                       \tag{7}
$$
A flat sampled adjoint with its copy factor takes a value
at $y$ to that very value at $x$. Differentiating the product
once therefore makes (7) telescope on every path to the
first term on the right of (6). The same is true if the
changed adjoint mixes several cells away from identity, as
long as its value at identity is still the original copy.
Each copy is an isometry for site means, so the square root
of (6) is at most the sum of the mean-square errors in (7)
taken to power $1/2$ at the individual steps.

This explains two obstructions to obtaining zero loss from
the earlier one-step construction. The effective mass at the
incoming level is the transferred pair. Replacing it by the
identity discards the finer variations in (1). Also, forcing
the whole change to vanish through degree two on stationary
fields need not give (7). A new measured row must carry its
stationary terms through the odd transfer.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
