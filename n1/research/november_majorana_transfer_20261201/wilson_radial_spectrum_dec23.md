# Absolute summation of signed Wilson spectral contributions

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D02 and D04. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the original signed prescriptions](wilson_radial_target_dec23.md)
and [series (1)–(4)](wilson_radial_series_dec23.md)
at **e0b114e5ed75f8c27d09776620e234a4226395db**.
In particular this includes the interior of the critical
search on sufficiently long cylinders. This note separates
the singular values even when a comparison with the absolute
Pfaffian has not been proved there.

## 1. An exact resolution in the original polynomial

Write $D=D_W(m)$, $A=D^\dagger D$. From the Wilson shifts
$$
 D=(4+m)1-\tfrac12
       \sum_{\nu\ {\rm axes}}
       [(1-\gamma_\nu)T_\nu+(1+\gamma_\nu)T_\nu^\dagger].
$$
The two terms of a single direction inside the factor $1/2$
combine with that factor to a unitary by the complementary
spin projections. Thus $\|D\|\le8+|m|<9$. In particular
$0\le1-A/81\le1$. Use the following smooth partition of
the singular values for an integer $J\ge1$:
$$
 \begin{aligned}
 w_*(x)&=(1-x^2/81)^J,&
 w_j(x)&=(x^2/81)(1-x^2/81)^j,\qquad 0\le j<J,\\
 w_*(x)+\sum_{\substack{0\le j<J\\{\rm powers}}}w_j(x)&=1,&
 K_j&=\tfrac1{81}(1-A/81)^jD^\dagger C^{-1}.
 \end{aligned}                                                       \tag{1}
$$
No change to the action or row normalization is made.
For $J\to\infty$, on $x\ge J^{-1/4}$ the first weight is
at most $e^{-\sqrt J/81}$, while on $x\le J^{-1}$ it differs
from one by at most $1/(81J)$. Thus the last unresolved part
contains the entire physical scale $x\le C a$ in the limit
below. This is a smooth low-energy separation. It does not
give a uniform bound for a discontinuous spectral projection
at every threshold.

At an invertible field $K_j=w_j(\sqrt A)D^{-1}C^{-1}$.
Indeed $C^T=-C$, $C^\dagger=C^{-1}$ and $D^T=C D C^{-1}$.
Taking the adjoint in the third identity gives
$\overline D=C D^\dagger C^{-1}$. Thus
$$
 K_j^T=-\tfrac1{81}D^\dagger(1-DD^\dagger/81)^j C^{-1}
          =-K_j ,
$$
using the ordered products also when $D$ is nonnormal.
For the undivided two-row field coefficient the piece with
index $j$ is the vacuum polynomial times $K_j$. Take the
full cofactor minus the sum of these pieces as the piece
labeled $*$. In particular at a zero of the vacuum the
**whole** cofactor is left in this last piece. On invertible
fields it is the vacuum times $w_*(\sqrt A)D^{-1}C^{-1}$.

For all degrees use one commuting marker $z_j$ per displayed
power and a marker $z_*$ for the remaining ordinary pairing.
At fixed links use the undivided corrected source polynomial
of the target, in its original sign. Multiply its part of
degree $k$ in equations and $k+p$ in ordinary fields by
$z_*^{p/2}$, then multiply the whole result by
$$
       \exp\!\left[
         \tfrac12\zeta^T F
          \left(\sum_{\substack{0\le j<J\\{\rm powers}}}
                               (z_*-z_j)K_j\right)F^T\zeta
                \right] .                                           \tag{2}
$$
Here $F$ stacks the **ordinary** covectors including $a^{5/2}$
and their actual transports, and $\zeta$ denotes the ordinary
tags. The power is integral on every nonzero term. At all
markers one the original polynomial returns exactly.
The plus in (2) compensates the minus for ordinary Wilson
**source** contractions. Hence on invertible fields this
marks every pairing by (1). The identity extends as a
polynomial prescription to the other fields by shifting
the real mass and passing to zero shift. Neither Pfaffian
division nor deletion of multiple zero slots is involved.

## 2. All powers up to a logarithmic depth

After integration let $\|\,\cdot\,\|_{r,z}$ sum the exterior
Fourier norms of all marker coefficients absolutely, using
unit radius on each marker. There exists a fixed $\delta>0$
depending only on the input bounds such that for
$J=\lfloor\delta\log(1/a)\rfloor$, at any fixed $R_1,R_2\le R$,
the integrated density $H(z)$ satisfies
$$
 \boxed{\begin{aligned}
  \|H(z)-H_{\rm mix}\|_{r,z}
      &\le C_R(B^8\sqrt\eta+\sqrt a),\\
  \|H(z)-H(z_*,\ldots,z_*)\|_{r,z}
      &\le C_R\sqrt a .
 \end{aligned}}                                                       \tag{3}
$$
Here $H_{\rm mix}$ is the integrated balanced part without
a marker. In particular the actual two-point function on the
given graph has a vanishing smooth low part and a summable
vanishing remainder. The same bounds apply to every bounded
test on the observed products of modulus at most one, and
after dividing by the integrated vacuum density on this graph.

For the proof expand the $j$th matrix in (1) in original
hops. For each starting site the sum of the norms of its
spin coefficients over words of length at most $2j+1$
is at most
$$
               \frac{13}{81}(1+13^2/81)^j .
$$
Indeed a Wilson matrix or its adjoint has one scalar term
bounded by five and eight hops with spin coefficient of
norm one. Every word has a single final position determined
by its start and steps, an ordered adjoint color product and
a scalar thermal sign. Counting the two end rays of each
ordinary contraction, every extra occurrence of (2) therefore
costs at most
$$
            C R_2^2\, a^5 a^{-4}\, C_0^J                             \tag{4}
$$
before the remaining position estimates. This includes
the sum over $j$, both markers in the difference, the finite
spin and color sums, and the dimension costs from (1) of
series with at most $2J+3$ monotone pieces per occurrence.
One must also control interference with the other endpoints.

Label $h$ such occurrences, $k$ mixed pairs and $p$ surplus
tags from the original factor before (2). Fix the first
two groups and their short words before placing the last.
In the directed placement proof of series §2 an endpoint
can now point to any of the $2h$ extra rays or $h$ extra
hopping words. Each of these is already placed and its
$2B$ neighborhood contains at most $C a^{-1}B^4$ fine
sites, using $2J+1\le C/a$. Thus no suppression is assigned
where a new bond could interfere. Incoming trees and
reciprocal cycles pay exactly the old bounds. The directed
choices divided by $p!$ now cost at most $e^{C(1+k+h+p)}$.
In the Fourier argument a length-$2J+1$ word can intersect
an isolated run many times. Split it into its single hops
when applying series (1). The resulting extra polynomial
$(1+2k+p+(2J+3)h)^D$ is at most $C^{1+k+p+Jh}$, absorbable
in (4) upon increasing $C_0$. No assumption on return times
of the hopping words has been made.

The labeled expansion divides by $k!p!h!$. The last factorial
comes directly from the exponential of (2). Dropping
distinctness only in the majorant now gives the upper bound
$$
        C\,\frac{(C R_1R_2)^k}{k!}
          (C R_2 B^4\eta^{1/4})^p
                         \frac{(C R_2^2 a C_0^J)^h}{h!}
$$
in the indicated absolute sum. Choose $\delta$ with
$\delta\log C_0<1/2$. Sum over $h\ge1$ for the second
line of (3). Add the $h=0$, $p\ge2$ terms for the first.
This controls the separated sums **after** the signed
integral, without interchanging its absolute value with
a gauge integral. Powers above $J-1$ have not been expanded:
their single label includes all unresolved low modes.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
