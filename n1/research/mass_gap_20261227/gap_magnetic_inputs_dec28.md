# One magnetic period in the actual adjoint-overlap integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205, B01/B09, auxiliary input to U1
construction and sectors. Input f1b31c3360c987f23a9eee86d12bfd7856a34457.
Work in this note and [XuGap](../mass_gap_formal_20261227/XuGap).
No grade change.

The first missing link for this calculation was a proof about **P itself**
at the fine cutoff. In particular the normalized gluino measure needs a
strictly positive denominator, and the reference point for that proof
must have no neutral zero mode. We take the same coupling as A whenever
the two ensembles are used together. The estimates below allow any
real value of that common parameter.

| Source at input | Blob | Choice |
|---|---|---|
| [Lattice inputs](gap_lattice_inputs_dec28.md) | cee20e00f962412bf950f97de2cc20247f74a82b | Slots, measure, spin, overlap, orientation |
| [Vacuum energy §1](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) | d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a | P with periodic spin, a single twist, Haar on a period |
| [Small §1](../overlap_adjoint_20261205/overlap_division_small_dec24.md) | f96d956f87a57a263ab083e8f49b8460e0f8896c | Initial lattice side is a multiple of 32 |
| [Band](gap_twisted_band_dec27.md) | e176c6c964288af87196c09aca8254ffd5346b38 | Distinguish flat and implanted fields |
| [Pair §1](gap_twisted_pair_dec27.md) | 0f4334c04f2629329b591f6da73ff810f4751549 | Target pair and compensated estimates |
| [Physical denominator §4](gap_physical_denominator_dec28.md) | d5aeeebabf793fadaf2c328a70f33c931391fe7c | No complementary plane |

## 1. Exact Haar change and cohomology

Write $n$ for the side **in fine sites**, positive and even for
the physical orientation. Coordinates $0,1,2,3$ in Lean correspond
to $1,2,3,4$ in Vacuum energy. Write $W_i(x)$ for the transition
on the positive edge, equal to quaternion $\mathbf i$ on the first
outgoing seam and $\mathbf j$ on the second, identity otherwise.
The adjoint matrices of those constants are exactly
$\operatorname{diag}(1,-1,-1)$ and $\operatorname{diag}(-1,1,-1)$.
There is no spin seam. On the two-seam intersection the two possible
orders of continuation differ by the central element $-1$, so
their conjugations agree.

Set $U_i(x)=V_i(x)W_i(x)$ for the original independent links $V$
of the period. Haar on all links is preserved by this fixed right
translation. For distinct directions write $b_{ij}(x)=1$ at the
intersection of the two outgoing seams of the first plane, zero
elsewhere. Define $z_{ij}=(-1)^{b_{ij}}$. The usual oriented square
of $W$ is $z_{ij}$. The corrected square in the integrand is
$$
 z_{ij}(x)\,U_\square(x;i,j)
 =V_i(x)\,(\operatorname{Ad}_{W_i(x)} V_j(x+e_i))\,
  (\operatorname{Ad}_{W_j(x)} V_i(x+e_j))^{-1} V_j(x)^{-1}.
 \tag{1}
$$
This follows by moving the central element through the two
transitions. Each transition is constant under the other direction.
Thus (1) is precisely the lifted square, also when both seams are
crossed. Local gauge changes now have ordinary periodic form on $U$.

The binary cochain is closed since each transverse difference
vanishes. Its sum on every translate of the first coordinate plane
is one in $\mathbb Z/2$, and the other five periods are zero.
For any periodic binary assignment on links the corresponding
sum of the coboundary is zero, by two cyclic changes of variables.
This proves non-exactness on every positive side. These facts
alone imply no index theorem for rough links.

[MagneticSeams](../mass_gap_formal_20261227/XuGap/MagneticSeams.lean),
[MagneticFlux](../mass_gap_formal_20261227/XuGap/MagneticFlux.lean)
and [MagneticAction](../mass_gap_formal_20261227/XuGap/MagneticAction.lean)
prove the identities, retain the original collar at (1), and give
a continuous, gauge-invariant, nonnegative gauge density positive
at $U=W$.

## 2. Quantitative lower bound without deleting a colour

Take $T_i$ with coefficients $\operatorname{Ad}_{U_i(x)}$, tensored
with the spin identity. The adjoint sees the same square with or
without the factor $z_{ij}$. On the closed support of the gauge
weight the fundamental defect of (1) is at most $1/120$. The
commutator bound is $1/60$, hence $H^2\ge 1/2$ for the Hermitian
Wilson kernel. At $U=W$ the commutators vanish and $H^2\ge1$.
See [PeriodicTransport](../mass_gap_formal_20261227/XuGap/PeriodicTransport.lean)
and [MagneticWilson](../mass_gap_formal_20261227/XuGap/MagneticWilson.lean).

Here is an energy estimate useful beyond this particular background.
Write $A=\Gamma H=VB$ with $B=|H|$, $V$ unitary and $D=(1+V)/2$.
Each directional term $A_i$ in $A=-1+\sum_i A_i$ obeys
$A_i^*A_i=A_i^*+A_i$. Thus $A_i-1$ is unitary and $\|B\|\le 3+4=7$.
For $B\ge1$, set $w=v+V^*v$. Direct expansion gives
$$
 \begin{aligned}
 \sum_{i=1}^2\|(1-T_i)v\|^2
 &\le 2\|v\|^2+2\operatorname{Re}\langle v,Av\rangle\\
 &\le \langle w,Bw\rangle
 \le 7\|w\|^2=28\|Dv\|^2 .
 \end{aligned} \tag{2}
$$
Indeed the two diagonal terms in the middle expansion each dominate
$\|v\|^2$, and $Vw=2Dv$. No commutation of the two polar factors
is needed. See [WilsonNorm](../mass_gap_formal_20261227/XuGap/WilsonNorm.lean)
and [PolarEnergy](../mass_gap_formal_20261227/XuGap/PolarEnergy.lean).

For the first colour, $(T_2)^n$ acts by minus one at every site
of the flat twisted field. For the other two, $(T_1)^n$ does so.
This follows by following the actual shifts along the whole circle,
including the wrap from the last site to zero. Summing over slots
first avoids imposing a common negative axis on all colours. Thus
$$
 4\|v\|^2\le\sum_{i=1}^2\|(1-T_i^n)v\|^2
 \le n^2\sum_{i=1}^2\|(1-T_i)v\|^2 .
$$
The last step telescopes unitaries. At $U=W$ we have proved
$$
             \boxed{\|v\|^2\le 7n^2\|D_P v\|^2}.                 \tag{3}
$$
See [MagneticCircle](../mass_gap_formal_20261227/XuGap/MagneticCircle.lean),
[MagneticWinding](../mass_gap_formal_20261227/XuGap/MagneticWinding.lean)
and [MagneticFloor](../mass_gap_formal_20261227/XuGap/MagneticFloor.lean).
The factor $n^2$ in (3) is essential to the scope. The Hilbert-space
mass threshold of U1 concerns a different operator and a different
limit.

## 3. The actual finite denominator

For a matrix $D$ on the full spin, site and colour space write
$F(D)=\operatorname{Pf}(CD)$ in the order of Lattice inputs. The
following version of the sign argument will allow local insertions.
Assume $D^TC=CD$, $DJ=J\bar D$ and $\|D-1\|\le1$. Then
$$
       F(D)\in[0,\infty),\qquad F(D)^2=\det D .                  \tag{4}
$$
The second identity follows by the polynomial square identity and
$\operatorname{Pf} C=1$ at even $n$. For the first, each matrix
$A_s=1+s(D-1)$ has the same two symmetries for real $s$. Hence its
Pfaffian is real by conjugation with $J$ of determinant one. For
$0\le s<1$, $\|A_s-1\|<1$, so $A_s$ is invertible. A negative
endpoint would give a zero at some $s<1$, by continuity from one.
This proof is [ChargePolynomial](../mass_gap_formal_20261227/XuGap/ChargePolynomial.lean).

All three premises hold for $D_P$ on the closed support. In particular
$\|D_P-1\|\le1$ follows from $D_P=(1+V)/2$. Reality holds because
all actual shifts are real and the sign extension is compatible with
conjugation. The spin part of the charge is the same in P and A.
[MagneticMajorana](../mass_gap_formal_20261227/XuGap/MagneticMajorana.lean)
and [MagneticGauge](../mass_gap_formal_20261227/XuGap/MagneticGauge.lean)
prove the identities and covariance including the spin factors.

Let $w_\beta^P$ be the product of the collared face weights on (1).
The integrand $w_\beta^P F(D_P)$ is continuous on the whole compact
link space, using the same continuous sign extension as in A and
multiplying by zero outside the support. It is real nonnegative
everywhere and strictly positive at $W$ by (3), (4) and positivity
of the collar at identity. Consequently, for *each* even positive
$n$ and every $\beta\in\mathbb R$,
$$
       0< Z_P(n,\beta)
       =\int w_\beta^P(U) F(D_P(U))\,d\mu_{\rm Haar}(U)<\infty .
                                                                 \tag{5}
$$
The proof uses full support of normalized product Haar. Dividing by
(5) gives a gauge-invariant probability measure. It is concentrated
on the regular set because the density is zero on the singular set.
This last observation is specific to the vacuum law. A marked
integral uses **undivided coefficients against Haar**. Its contribution
from the singular set can be essential.

See [MagneticVacuum](../mass_gap_formal_20261227/XuGap/MagneticVacuum.lean)
and [MagneticLaw](../mass_gap_formal_20261227/XuGap/MagneticLaw.lean).
The proofs do not assume an index or a lower bound on the density of
any particular sector.

### Verification and outstanding estimates

The fifteen modules linked in §§1–3 were compiled against the pinned
Lean 4.19 project with `lean -j2 --trust=0`
in dependency order, and the 125 declaration reports checked with the
project audit. Only propositional extensionality, classical choice and
quotient soundness occur among their reported axioms.

Equation (5) has no uniformity in the refinement depth. In particular
it gives no lower bound on $\exp(-u_0^P)Z_P$ independent of that depth.
The four-mode component of Band, strict positivity of the separated
marked integral there, transfer to A, and the continuum assumptions
in the U1 inventory need separate proofs. The single-twist geometry
here has no constant neutral colour. No result for a two-plane
Abelian background is imported.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
