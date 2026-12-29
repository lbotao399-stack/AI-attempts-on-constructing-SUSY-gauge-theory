# A shorter spatial exponent valid over the full microscopic range

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

## 1. The two uses of a site estimate

Use [Law (1)–(8)](law.md), [Sites §§1–5](../overlap_division_sites_dec24.md)
and [Retained §§1–3](../overlap_division_retained_dec24.md).
The proof in [Links §1](../../mass_gap_d01_vanishing_sea_mass_20261229/links.md) stops the
distance gain at $y$. For ordinary coordinates we instead
reduce the exponent. For the extra coordinates created
by differentiating a passage we keep the old exponent
and its short range. Both choices use the full mass.

Put $\varepsilon=10^{-9}$. In this note $\lambda=3-\varepsilon$
is the decay exponent of Sites, unrelated to a displacement.
As there, a length $l_i$ is a nonnegative integer with
$l_i\le n-t$ and $l$ without a subscript is the fixed ratio.
Use the following data for the labels in Sites (1)–(2).

* For $b$ original coordinates use weight
  $\omega_i=(1+b)^{-1}$, exponent $\alpha_i=49/50$.
  Their lengths may extend to $n-t$.
* For the extra groups of [Bonds (1)–(7)](../overlap_division_bonds_dec24.md)
  and [Moving (2)](../overlap_division_moving_dec24.md)
  use $\omega_i=1$, $\alpha_i=3-2\varepsilon$ and
  $l^{l_i}\le y$. They have bounded size,
  distinct groups separated by at least $a^{-1/100}$
  and total size at most $a^{-1/1000}$. For
  [Fourier §§1–2](../overlap_division_fourier_dec25.md)
  use instead its fixed number of separated groups.
  The event labels have zero length. One may take
  no extra groups.
* Require Sites (1) for the positive lengths relative
  to all the **probe** and event locations in the word.
  The uniform mass is a background in this estimate,
  with no separation from any probe. Repeated individual
  coordinates vanish. In a nonzero paired term at most
  three compulsory complete lines of each chirality
  occur at a given site after color expansion.

Let $I$ denote the ordered individual slot list including
the additional coordinates, and $\mathcal B$ the joint
event with $q$ prescribed flag or noise labels of
Retained §2. With $S_y=\exp((\log\log y)^2)$ we claim
$$
 [\mathbf1_{\mathcal B}\|T^m_{I,t}\|]_m
 \le K_t' e^{-c S_y^2 q}(C y^\varepsilon)^{q+|I|/2}
     \prod_{\substack{i\in I\\\mathrm{slots}}}
                   \omega_i^{-1/2}l^{-\alpha_i l_i/2}.              \tag{1}
$$
The event factors have weight one. As in Retained, a
failure label uses its actual smooth majorant or assigned
seed and is present in both paired factors. In particular
the rate in (1) can be reduced by a fixed positive factor.
Neither final-state positivity nor a covariance inverse
is used to change the length of a probe.

## 2. Proof at a distinguished label

Use the radii and allowances of Sites (4)–(5) with
$\theta$ there replaced by $\alpha_i$ at each label,
so the allowance at the $r$th step is
$$
 C_h y^{-\varepsilon}\omega_i
                  l^{\alpha_i\min(r,l_i)-\lambda r}.               \tag{2}
$$
The descendant sum of Sites (2) for the original labels
is at most one by the total of their weights. For the
large separated family use Sites §4, bounded multiplicity
at $l^r<c a^{-1/100}$ and at most
$C a^{\lambda/100-1/1000} y^3$ otherwise. For the fixed
Fourier family use its fixed total. The weighted hit in
[Marked step (1)](../overlap_division_local_dec24.md)
costs at most $C(1+b(y))^4 y^{-\varepsilon}$,
where $b(y)$ is the cover radius of Sites, with the
actual smaller cover radii on subsequent steps.

Use the union of the raw marks and the mass factors on
one left $X$ list. Any repeat on that list vanishes
before taking the majorant. The new mass term is a
signed color sum, site by site, of the same type as
a compulsory even probe. At later steps keep the
mass powers on every term, including in an assigned
exceptional array. Their pure hit costs at most
$P_N\rho a_{n-r}$ by Law (5). This fits the original
smallness allowance with room after the same delay.
In the proof of Marked step (2) single out the
occurrence carrying the specified probe. The other
inputs can use the sum of the pure mass hit and the
probe hit. Equivalently, use arbitrarily many
square-zero copies of the uniform mass as in
[Analytic §1](../../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md), ordering genuine
probes first in the anchor choice. The bound at the
distinguished probe uses all choices of its location
in the connected sum. There is no derivative in mass
order on the chart. For fixed $l$ take $y$ large and
the original minimum coupling large as in Sites §3,
so the linear and small nonlinear estimates together
are at most $l^{-\lambda}$ before the radius increase.
The initial event gain per actual seed in Retained §2
is untouched by the raw even insertions. At a noise
event the same real majorant is kept inside the
conditional draw. Changing weights does not change
any of these tests.

For a contribution with at least two probes or events
the support still contains their projected positions.
The traversal in Sites (6) pays the missing increases
to the **final** radii of all of them, since
$\alpha_i\le 3-2\varepsilon$. The mass positions
can only increase the required support. With just
one label pass to the next radius as in Sites §3.
These are the full induction estimates for increments.
A scalar with only an event has no outstanding increase.
It remains to pay the premature numerical extraction
of a single compulsory bilinear.

## 3. The single bilinear that can now give a scalar

Restrict to one probe $i$ and no other probes or events.
At the raw end the part carrying mass as well is zero in
the **exponent**. A scalar carrying $i$ alone at mass
degree zero vanishes by charge two modulo four on the
reference. Thus the new case has positive mass degree.
Before any increases of the probe radius let $B_r^+$
denote the absolute cost of terms with this probe and
positive mass degree, including the scalar newly extracted
at this step. For $r\ge1$, in units of the **initial**
probe radius, the one distinguished occurrence gives
$$
 B_r^+\le \tfrac12 l^{-\lambda} B_{r-1}^+
       +P_N\rho\, a l^{r-1}
          C_h y^{-\varepsilon}\omega_i l^{-\lambda(r-1)},
 \qquad B_0^+=0 .                                                    \tag{3}
$$
Indeed the linear term acts on the previously mixed
occurrence and costs $C l^{-3}$ by Marked step (2).
Any nonlinear term must have a pure mass occurrence
because the probe occurs only once. Sum all such
other occurrences by the derivative of the geometric
bound of [Connected §2](../overlap_division_connected_dec24.md)
using Law (5). The factor $P_N$ includes all conversions
from anchored to hit costs and the fixed first-step
losses. This argument also accounts for contractions
of a raw bilinear with a mass on its own site.
The scalar just removed does not propagate.

Summing (3), using $l^{1-\lambda}<1$, gives
$$
       \sum_{\substack{1\le r\le n-t\\\mathrm{steps}}} B_r^+
          \le P_N \rho\, a\, y^{-\varepsilon}\omega_i .
$$
The **entire** missing radius factor can now be charged.
For the original probes and for the extra probes respectively,
$$
 a l^{\alpha_i l_i}\le
 \begin{cases}
   (a_0^1)^{49/50} a^{1/50},& i\ \mathrm{original},\\
   a y^3,& i\ \mathrm{extra}.
 \end{cases}                                                        \tag{4}
$$
This costs a bounded amount per probe including $P_N\rho$.
Using $3-2\varepsilon$ over the whole interval would
leave an inverse power of $a$ in (4).

The other scalar sums are bounded by summing (2), at
most $C$ per label since $\lambda-\alpha_i\ge\varepsilon$.
At $t$ use Law (7)–(8), the remaining exponential and
packing sums, and the norm $2^{3V_t}$ of the positive
row. All mass-only numbers have already been removed
from each numerator and the same vacuum. This bounds
every integrated paired reading by the product of
inverse radii times $K_t' e^{C(|I|+q)}$ with the stated
event gains. Law (3) applied at the original slots
and Cauchy–Schwarz on the two sublists give (1).
The same radii and lengths may be used on either
sublist. The sum over all assignments costs at most
$2^{|I|}$.

In particular write $d_i$ for one plus the nearest
other slot distance in the periodic maximum metric,
capped at $l^{n-t}$, with the cap alone for a lone slot.
For $b$ original coordinates without events use the
largest admissible lengths. With $p=49/100$ this gives
$$
 [\|T^m_{I,t}\|]_m
  \le K_t'\big[C(1+b)^{1/2}y^{\varepsilon/2} b(y)^p\big]^b
               \prod_{\substack{i\in I\\\mathrm{slots}}}d_i^{-p}.
                                                                         \tag{5}
$$
At repeated sites $d_i=1$. The ability to charge
(4) will be used together with spatial counting,
not alone as a summability estimate.
