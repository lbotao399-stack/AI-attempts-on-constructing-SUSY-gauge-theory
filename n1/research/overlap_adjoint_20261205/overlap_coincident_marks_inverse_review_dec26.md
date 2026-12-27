# Scientific review of the inverse on nested noisy grids

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2
and E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root
wrote the proof. I am OpenAI Codex GPT-6 /root/heat_audit,
a distinct same-family internal AI reviewer. I also reviewed
Graph, Exchange, Legendre and Joint.

**ACCEPT [Inverse §§1–4](overlap_coincident_marks_inverse_dec26.md)**
at blob **c80f15c18716c5aa5ebd862ab497ebd919be5bea**
under the stated real-tilt, adjoint and fixed-test hypotheses.
All eighteen local inputs match
**c8c1f3d6efba4c2b557806174638a9d36e3c3024**.
Fourteen agree with **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
The other four are [Joint](overlap_coincident_marks_joint_dec26.md)
**a3348140cdf037f67baf19cd973978ded77665be**,
[Local](overlap_coincident_marks_local_dec26.md)
**63265d27875b070485be750f12df15deb2480396**,
[Passage](overlap_coincident_marks_passage_dec26.md)
**07ba6c3577f121e5e19d18a2696a878d1976f1ef** and
[Legendre](overlap_coincident_marks_legendre_dec26.md)
**7d81af69a0cf64755edfd1d10f6c5cbc408ddd6c**.
I checked the shared ordered transfer in Proposition 118.6
and Lemma 118.7 on pp. 954–955 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

## 1. Shared births and the Hermitian estimate

Fix the links. In the units of [Blocking §3](uv20_exact_blocking.md)
the transfer between distinct consecutive requested widths is
$r_i^{-1/2}Q_{r_i}$. The disjoint intervals of noise have source
coefficients $c_{r_i}$ by [Signed blocking §1](overlap_spin_blocking_dec25.md).
For $j\ge i$ the total noise at width $i$ has coefficient $c_{b_i}$
since
$$
      c_{r_i}+r_i^{-1}c_{b_{i-1}}=c_{b_i}.
$$
The cross block from $i$ to $j$ is this coefficient times the
actual signed transport $(b_i/b_j)^{1/2}Q_{b_j/b_i}$ followed by
$C^{-1}$. On one small cell its scalar multiplier is
$$
 c_{b_i}(b_i/b_j)^{5/2}
    =\frac{a^4 b_i^4\,a(b_i-1)}
           {2u_i^{5/2}u_j^{5/2}} .
$$
This is [Block (3)](overlap_microscopic_marks_block_dec26.md)
with the two coordinate conversions. Replacing the first
$c_{b_1}$ by $1/2$ adds $1/(2b_i)$ on every diagonal block,
by the same recurrence. The difference in the direct sum has
norm bounded by $\|L\|^2/(2b_1)$ before gauge integration.
The cross blocks must use the same $L$ on both ends on each
draw. No independent copy of a repeated coordinate enters.

By [Amputation (5)–(7)](full_source_legendre_axial_dec07.md),
the fine inverse on regular fields has Hermitian part one.
The signed coisometry is real and spin blind, giving first
diagonal Hermitian part $c_{b_1}+1/b_1=s_{b_1}$. At a nonempty
kernel the even chiral nullities and index divisible by four
give at least four slots by
[Spin regulator §2](overlap_spin_regulator_dec25.md).
Both the vacuum and two-source integral vanish there. This
argument uses the polynomial continuation only at those degrees.
At zero spectators and marks the degree-one term of the
source polynomial vanishes by parity. Thus the quadratic
logarithm uses just the integrated
two-source coefficient divided by the tilted vacuum.

For a direct sum vector $v$, $\|Sv\|^2\le\|v\|^2/3$ since
distinct input blocks reach different output blocks. Thus
$$
 \operatorname{Re}(v^\dagger JCv)
 \ge \tfrac13\mathbb E_g\|L^Tv\|^2
 \ge \frac{\|v\|^2}{3(1+1/\sqrt3)^2}
 =\frac{\|v\|^2}{4+2\sqrt3}.
$$
Here $L^T=L^\dagger$ and the same tilted vacuum weights the
whole congruence. Unitarity of $C$ proves (1). At one width
the improved bound is $2b_1/(b_1+1)$. The comparison body
uses $1/2$ instead of $s_{b_1}$ and obeys (1) as well.

## 2. Finite inversion and the correction

The tilted empty coefficients in both calculations are at
least $\exp(-T\sum_{i\ {\rm gauge\ labels}}\|h_i\|_\infty)$
by [Graph §4](overlap_microscopic_marks_graph_dec26.md).
Joint (1), Local (5) and Block (1) on proper sublists give
(4). For fixed lists the extra birth change costs at most
$C_\delta a\exp(C_\delta y^\delta)$ by Local (3).
For $0<\delta<1/5$ one has $y^\delta/(y^{1/5}\log y)\to0$
and $\log(1/a)$ is linear in $y$ up to a constant.
Thus the change and all positive powers from the proper
sublists fit (4). The bounded factors from derivatives
of $e^{g\cdot h}$ are allowed also for noninvariant tests.

Keep $(\omega,\tau)$ fixed in the source change. Its total
linear part has diagonal blocks $J,1$ and a possible off-diagonal
block in the first row. Consequently the inverse may have
a displacement at $\varphi=0$. At each higher total degree
multiplication of the residual by $-J^{-1}$ corrects that degree.
Changing an argument of a nonlinear term by this correction
increases its degree strictly beyond the degree being solved.
This proves uniqueness through the last exterior degree.
The inverse Jacobian at the resulting source uses a finite
nilpotent expansion around $J$. Matrix differences use
$J^{-1}-J_P^{-1}=J^{-1}(J_P-J)J_P^{-1}$ at zero odd arguments.
With scalar reciprocals bounded, differentiating any fixed
number of times adds only a fixed number of factors.
Any fixed power of the bound from Local (3) on these factors
is absorbed by decreasing $c$ in (4). The convergence of $P_N$
uses the selected fixed graph of
[Joint limits §§1–3](overlap_joint_schedule_limits_dec26.md).
A moving graph has a comparison bound here.

In $\log(P_N+\tau_1\tau_2 R_N)$ the increment is exactly
$\tau_1\tau_2 R_N/(P_N|_{\tau=0})$. The induced displacement
$\delta\eta$ is in the same square-zero ideal. At fixed
classical field the two displacement terms in $\mathcal K$ are
$$
  (\delta\eta)^T\partial_\eta^L\log P_N
                  -(\delta\eta)^T\varphi=0
$$
at the old inverse. Hence the sign in (6) is plus. The mark
factor kills every marked term in the remaining substitution.
For $\Gamma$ the separate subtraction evaluates the ratio at
$\eta=0$. The identity $\partial_\varphi^L\mathcal K=\eta$
also follows since $-\eta^T\delta\varphi=(\delta\varphi)^T\eta$,
as in [Two-current (9)](double_current_legendre_contacts_dec08.md).

The correction still contains at least two equation sources
after substitution. To recover it from the full $\mathcal K$
comparison, compose with the bounded direct zero-mark source
map of $P_N$ and multiply by its zero-mark polynomial.
At zero ordinary source, no auxiliary slots and zero tilt,
two equations in a common least-width cell read Local (4).
Choosing the same color, using $C$ to choose the two spin
entries and taking profiles of nonzero product integral
recovers each $\kappa_{\alpha\beta}$. This proves necessity
on the stated full set of tests. The converse follows by
boundedness of the fixed connectors and all the comparison
operations. The scalar retained in $\mathcal K$ is needed
for this criterion.

## 3. Exchange and the two gauge arguments

At $\omega=0$ parity kills the two comparison singletons.
For the actual singleton, resolve its fine source part on
the least noisy grid first. The larger-grid connectors and
the shared birth coefficients are bounded functions on $W$.
In [Exchange §2](overlap_microscopic_marks_exchange_dec26.md)
the available stretch is disjoint from those measured walks.
The other configurations use the supremum of the multipliers.
Thus the fine part at odd degree $k$ has exponent $k/2+1$
before losses. Restoring the even noise leaves at least $3/2$.
The unmarked inverse and full zero-mark Jacobian inverse
have bounded coefficients at fixed dimension by (1) and (4).
The two differentiated singleton factors of the positive
exchange in [Marked (4)](overlap_marked_identity_dec26.md)
therefore give $C_\epsilon a^{3-\epsilon}$ after substitution.
This estimate concerns the actual exchange without spectator
variables. With one width Exchange (2) gives the further
degree gain, and Legendre (2)–(3) and Passage (1) give (8).

For one width the limiting source exponential is
$\exp(\eta^TC^{-1}\eta/4)$, hence $\eta_P=2C\varphi$
and $\Gamma_{P_N}=\varphi^TC\varphi$ at $\omega=0$.
At several widths a factorized tilt still gives a common
measured factor in the two integrals. For a joint tilt
the quadratic part of $P_{12}/P_0$ is
$p_0^{-1}B_{12}-p_{12}p_0^{-2}B_0$, giving (9) by the
linear inverse alone. Neither the gauge test nor a shared
connector may generally be removed from the two integrals.

## 4. Finite checks and scope

I used **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error**. The [amputation](check_full_source_legendre_axial_dec07.py),
[two-current](check_double_current_legendre_contacts_dec08.py),
[joint schedule](check_overlap_joint_schedule_dec26.py) and
[microscopic](check_overlap_microscopic_marks_dec26.py) checks
passed. I separately checked 118,272 exact noise entries on
508 lists of signed coordinate coisometries, including 256
starting at the bare grid. I also checked 722 scalar mixtures
for the numerator in (9). In 48 ten-variable exterior examples
I inverted both source maps with four spectators and two marks,
verified (6), undid the substitution and recovered the original
two-mark correction. Zero source and zero classical field gave
different correction readings in all 48. These checks are finite.

Only (1) gives the uniform inverse statement across distinct
noisy grids. The limiting and differentiated comparisons use
the fixed lists and tests. The argument does not establish
Local (7), a uniform inverse on noiseless sources, a local
Ward identity or a gap. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
