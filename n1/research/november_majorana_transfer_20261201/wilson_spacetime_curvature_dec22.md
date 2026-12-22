# Joint curvature, gluino, equation and one-current estimates in physical units

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.
The spacetime readings on this branch are at
**3ac0cfb5c8db0c3bccabff36fc9de9412d4f3ce2**.

## 1. All fixed orders

Use [the clover insertions (1) and pair operations (2)–(5)](wilson_spacetime_pairs_dec22.md)
on the [physical Wilson readings (1)–(3)](wilson_spacetime_readings_dec22.md).
In particular $r\ge1$ with no upper bound independent of the
chosen order. Mark the readings made with that single test
prescription by a superscript $\mathrm{sub}$. The readings without it
retain only the original joint equation subtraction.
All statements use the physical $Z_1$, all coincident ordered rows
and the entire mass cap. Then
$$
 \boxed{\displaystyle
   \mathcal A_s(\mathcal I^{\rm sub})\le C a\beta^D\mathcal T(\Phi),
   \qquad
   \mathcal A_s(\mathcal S_\mu^{\rm sub})
      +\mathcal A_s(\mathcal B^{\rm sub})
          \le C a^{1/2}\beta^D\mathcal T(\Phi) .}                    \tag{1}
$$
Constants may depend on fixed orders, support, local coefficient
bounds and the polynomial observation bound. They do not grow
with the long period $L_1$ beyond its required threshold.
Section 3 below extracts the unmodified readings, including
their possible singular pair terms.

Use the notation $p,h,q$ in the readings, so an equation
paired to a gluino in $O$ fixes its site, and an equation
hitting a front slot fixes its site relative to the front
anchor. Use $e$ in pairs §3 for the number of excess moving
occurrences after allowing two per mobile component. It is
computed in each projected graph separately. The powers of
$a$ left after (5) of that proof, **before** any Taylor gain,
are bounded from below by the following entries. Fixed powers
of $\beta$ are left implicit.
$$
\begin{array}{c|l}
 \text{term} & \text{power}\\ \hline
 \mathcal I & p/2+3h/2+2e\\
 \mathcal S_\mu,\mathcal B,\quad q=0 & -2+p/2+3h/2+2e\\
 \mathcal B,\quad q=1 & -1+p/2+3h/2+2e\\
 \mathcal B,\quad q=2 & -3/2+p/2+3h/2+2e\\
 \mathcal B,\quad q=3 & p/2+3h/2+2e
\end{array}                                                         \tag{2}
$$
For the current with $q=1$ add one to the third line.
No higher $q$ is possible for the current.

For the first line subtract $4u_0=2(p+r-e)$ from
$5p/2+3h/2+2r$. For $q=1$ the moving count includes one
equation occurrence, so subtract $2(p+r+1-e)$ instead,
starting with $-1/2+5p/2+3(h+1)/2+2r$ for the breaking.
For $q\ge2$ first subtract four for the anchor, then
$2(p+r-e)$ for the mobile counts. The bounded local coefficients
at the forced slots are handled by [forest §2](wilson_spacetime_forest_dec22.md)
after projection. No inverse of a background gluino matrix enters.

## 2. The free front in (2)

At $q=0$ there is a complete current or breaking sum. As in
[the free front (4)](wilson_spacetime_ward_dec22.md) keep the
entire front, since the contact sign for the breaking depends
only on its odd parity. The clovers (1) of the pair prescription
are gauge covariant. In addition to the old link variations,
the derivative now acts on each of their four leaves, replacing
one link with the original endpoint gluino variation of (15)
of the Ward identity. Each replacement carries $g$ and the
original $1/g$ is retained on the clover. The number of bonds
at an insertion is bounded. With the original and differentiated
Fourier matrices, these are exactly the local or arm costs of
forest §2. Taylor coefficients and the set of permitted pairs
are independent of the gauge field and of the free front site.
Thus the same Ward identity holds mode by mode with these tests.

Summing the current at **all** times costs at most
$C a^{-2}\beta^D$ by [occupied slice (2)–(3)](wilson_spacetime_occupied_dec22.md).
This applies to the differentiated front test too. The remaining
source variation costs at most $C a^{-1/2}\beta^D$. Thus the
second line of (2) holds separately for the current part and
the full variation. Terms with $\Lambda>H_0$ are negligible by
the fixed-site estimate even with the whole sum and either
front. The argument uses only one free front.

When $e\ge1$, the first line of (2) is at least two. For $q=0$
with an odd front $p+h$ is odd, giving at least $1/2$ after
the current sum. Each $q>0$ line is at least $1/2$ as well.
When $e=0$ the pair prescription gains two more powers up to
polynomials in $\beta$ by pairs §3, including the exceptions
estimated by placement count. Thus every line has the required
positive power. This proves (1), even with $a^2$ in its first
bound. All tests here use only the original site weights and the
pair prescription on the external arguments. In particular no
extra Ward coefficient was chosen according to the spectator.

## 3. Where the unmodified coefficients can survive

We give the singular terms also without imposing (3) of the
pair prescription. Use the original contacts in the readings.
For each actual assignment use the following list of positions:
the $p$ remaining ordinary fields, all $r$ clovers, and the
one forced equation site when $q=1$. There are no other
positions in this list. Define $\mathcal I_{\rm diag}$,
$\mathcal S_{\mu,{\rm diag}}$ and $\mathcal B_{\rm diag}$ by
the following replacements of the joint test on each such term.

* Sum over all perfect matchings of that list, giving zero
  if it has odd length. Require the same cell and tree distance
  at most $H_0$ in each pair. Keep all actual fields and signs
  from that assignment.
* Use the product of first-order Taylor operations (2) of the
  pair prescription along the matching and **positive** weight
  one per matching. For a pair with no clover, average the two
  directions. There is no Taylor operation on the front argument.

These are explicit distributions on pair diagonals, distinct
from the common subtraction rule itself. For example with
$k=l=0$, $O=1$, two clovers, no front, plane choices $p_1,p_2$
and color entries $i_1,i_2$, write $F^{{\rm root}}$ for the
transported clover of (1) there without its scalar factor.
With the original observed density understood in the brackets,
the result is
$$
 \mathcal I_{\rm diag}(\Phi)=\frac{a^4}{g^2}
   \sum_{\substack{u,v\ {\rm sites\ in\ the\ same\ cell}\\
                      {\rm tree\ distance}\le H_0}}
     (P_{12}\Phi)(au,av)
     \left\langle F^{{\rm root},i_1}_{p_1}(u)
                  F^{{\rm root},i_2}_{p_2}(v)\right\rangle .
$$
Use the original fine law in these formulas, without a factorization
of different pairs. For any of the three choices, denoted here by
$\mathcal R$, one has
$$
 \boxed{\displaystyle
   \mathcal A_s(\mathcal R-\mathcal R_{\rm diag})
       \le C a^{1/2}\beta^D\mathcal T(\Phi).}                        \tag{3}
$$
For the first choice $\mathcal I$ the power may be taken to be two.

Indeed the number of matchings is bounded at fixed order.
Consequently the long part and the short terms with $e\ge1$
already obey these bounds on both sides of the difference by
(2). The same is true at $e=0$ on the exceptional tuples in
pairs §3 by the additional placement factor. On a remaining
tuple every mobile pair is in one cell at tree distance at
most $H_0$, and the different pairs are farther apart than
$H_0$ in lattice distance. Thus the perfect matching on the
displayed list is **unique**. Telescope the identity minus its
product of Taylor operations. Each difference gains $C a^2 H_0^2$
by the same second derivative estimate, now allowing either
direction for ordinary pairs as well. The free-front estimate
still applies since the selection was independent of that site.
This gives (3). In this proof the matching used for the estimate
can be recognized in each fused term. The definition of the
diagonal distribution itself uses neither those labels nor a
gauge-field-dependent selection.

In particular, without any front the original coefficient
norm is bounded by $C\beta^D\mathcal T(\Phi)$ by the first line
of (2). A nonzero result through order one can come only from
$k=l$, $h=p=0$, with all gluino equation pairs made, and an even
number of clovers matched in pairs. The estimate for the other
terms follows directly from the first line of (2) and $p+h$
even. Equation (3) controls the error after the actual diagonal
terms are retained. It does **not** assert the convergence or
boundedness of those unsubtracted contact coefficients.

## 4. The continuum scope

The prescription (2)–(3) of the pair calculation defines one
choice of distributional extension for these transported probes,
in addition to the existing equation contact rule. Equation (1)
proves convergence to zero at every fixed order with at least
one such clover. The raw and extended readings agree away from
the specified pair diagonals. At $r=0$ use the original
[readings (1)](wilson_spacetime_readings_dec22.md), including
the actual $+C^{-1}$ mixed contact in field order. These
bounds also hold in supremum norm against the stated observed
gauge arrays. None requires deleting a vanishing Pfaffian
or introducing a second fermion.

The new contact choice fixes no physical transformation
normalization. In particular it need not preserve a prescribed
renormalized contact for other composites. The result is about
individual transported fields and a single current or breaking.
An unsplit local product such as the action density at its own
canonical dimension, two freely summed supercurrents, and the
whole interacting critical hierarchy remain outside it.
The vanishing separated coefficients of these transported tests
supply no interaction witness.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
