# Scientific review of the decreasing cover weight

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2,
with E07.2 and E12.2 inputs. Li Botao, operator.
Main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
Reviewed on **f846ea9daf4441ccdb8c6fcc845c4412511bbe0e**.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI
Codex GPT-6 /root/folded_review, a distinct same-family
internal AI reviewer. I previously reviewed Short,
Variation and parts of the microscopic estimates.

**ACCEPT** [Cover (1)–(7)](overlap_coincident_marks_cover_dec26.md)
**87856cdc0193ef70861945142f15425da0555f2b** on the
stated real trajectory with its finite reserve choices.
All twelve proof pins matched, including
[Source (4)](overlap_coincident_marks_source_dec26.md)
**4a7b02bd999b354ad9bae84ba4b2abece8858b4b** and
[Short](overlap_coincident_marks_short_dec26.md)
**0b96b8700d3fddc70fd4a95ace221cf8b8d4e113**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
in particular (11.6)–(11.7), Lemma 11.1, (12.1)–(12.14)
and the indicator and clipping estimates in §15.

## 1. Ordinary vertices and the flags

Use $y=x_N$ at the microscopic level and
$\lambda=\lambda_{r+1}$ on the step from $r+1$ to $r$.
The bound needed on other vertices is stronger than
mere convergence of their site hit to zero.
In the first $m$ steps of Cover (2), $x_r\ge y/2$.
The unmarked estimates of Integration §§3–4 with
Step (3)–(4) thus give the ordinary hit in Cover (3).
At a nonempty physical sublist the worst per-root
power of $M_{0,r+1}$ in Products (6) is $-2/5$.
Its logarithmic scale is at least a positive constant
times $y$, so a fixed power of $y$ at a failed bare
clover is harmless. The deterministic scalar was
already taken out of these sums.

**Check on the indicator changes.** The coarse preliminary
bound proportional to $|d_{\rm loc}|+|d_q|$ at the end of
[Step §3](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8**
alone would be insufficient here. Retain the individual
bounds of [Reset §§2–3](overlap_occupied_reset_dec24.md)
**24c9d1a2838b102f244d857bf10b0a29ab61f043** and
the paragraph following November (15.10).
For the direct price above threshold the compact chord
gives a factor $t_r$, and below threshold $t_r^2$.
The relaxed squared-row discrepancy retains $t_r^2$
with the path moments. Thus for these two shifts, before
the scale polynomials, the relevant estimate is
$$
  (|d_{\rm loc}|+|d_q|)(t_r+t_r^2)
    \le C_j w_r(t_r^{-1}+1)
    = C_j x_{r+1}^{-1/2}(1+t_r).
$$
Here $t_r,w_r$ are Step's link and remainder scales.
Constant, clover alignment and spin corrections use
the regular size or $w_r$. The earlier base shift
has the same $t_r$ gain on a failed selector and the
conversion corrections have the small hit in
[Generated §§1–3](overlap_occupied_generated_dec24.md)
**a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb** and
[Normalization §§1–3](overlap_order_normalization_dec26.md)
**6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.
This verifies (3) also at these mergers.

## 2. One distinguished vertex

* The input, every connected set containing it, and
  the corresponding omitted cluster each carry one copy
  of the even square-zero variable. At a given sum the
  root is unique. The repeated-occurrence divisor on
  $q$ other numbered vertices is $1/q!$. Lemma 12.1
  first bounds descendants of an ordinary child using
  its own spare unit. At a root of cover $n'$ the
  exponential then costs at most
  $\exp(C(1+b_r)^4 B n')$. With $1/40$ for each
  ordinary and volume loss the ratio of its coefficient
  to $\lambda$ is bounded by
  $C y^{-1/2+2/40+2/5}=C y^{-1/20}$.
  This avoids charging a reciprocal power of $\lambda$
  per child. The Penrose estimate in (12.14) and the
  negative correction exponential count a cluster
  meeting several flagged supports only once.
* In (11.6) all guard arguments remain in the list.
  The telescope chooses at most one representative
  per position in that list. Shared representatives
  give one event with bounded background multiplicity,
  retaining the separate inherited weights. Seed
  placements in (12.10) use their own gains. The
  original assigned sets and all negative answers
  determine the merged selection. There is no free
  sum over answers at the sites of the connector.
* With six derivatives and two distance powers the
  change of anchor costs at most degree $2(6+1)$
  in the diameter for the directions and slot moment.
  The number of differentiated positions, the score
  and the remaining size polynomials have fixed degree.
  Apply Cover (5) to their total size, spending fixed
  multiples of $\lambda$ on the root only. The high
  orders of the unmarked construction are already
  included in the ordinary bounds.
* In the one common Gaussian marginal the modulus
  multiplier $(|\beta|/\operatorname{Re}\beta)^{\dim I/2}$
  is exactly one at the real fitted coupling $\beta$,
  with $I$ the read coordinates. In (12.6) the held
  Jacobian cancels on return to $Z$. Through order
  six the score costs the Gaussian moment of order
  at most 24 for its squared bound, polynomial in
  the dimension. The joint ratio tilt costs its sum
  of selected weights, and the shared large coordinates
  cost their distinct-event bound. This uses (12.5)
  on one law with all crossing rows. The upper estimate
  for a complex disk would give an uncontrolled
  exponential in the distinguished size.

## 3. Projection and accumulated cost

With $A_0$ the fixed total reserve multiplier, the old
cover $n$ in Cover (6) costs at most $\lambda n/4$
in the exponent from projection, by the pre-ratio
choice $A_0 C_j/L\le1/4$. A finite number of other
fractions pays the old-size polynomials by (5).
For the other terms use the fixed exponent $2A_0$,
the remaining kernel rate and the prescribed slot
gain of Integration §4. The full raw list labels
fix each send and acceptance. At most six kernel
factors lose their gain to derivatives.
[Common §1](overlap_schedule_common_dec26.md)
**c07cdcd69795530093b3566ba10ce8640ca61923**
allows these finite choices on both adjacent indices
before placing the plateaus. No ratio needs to depend
on the length of an individual insertion.

The doubling rule gives exponent two at $N-m$.
The logarithm of the cost through those steps is
bounded by $C(1+\log y)^2$ in addition to the
initial walk cost with exponent $4/3-2/5=14/15$.
Both are negligible relative to $\log M$ for
$M=a_0/a$. The original volume and source factor
is $d^4a/(3u^5)$ at period $d$ and width $u$.
The summed-anchor calculation of Short §3 now
applies without another child count. The pure
physical scalar retains its original compensation,
including when the distinguished term became a number.

I used **git hash-object**, **git rev-parse**, **git ls-tree**,
**sed**, **rg** and **python3 -I -B -W error** via stdin.
Exact arithmetic compared 35 coefficients of the rooted
exponential recursion against spanning-tree determinants
on 27,305 numbered lists, 26,980 with repeated ordinary
labels. I also checked 1,705 alternating connected-graph
bounds and 1,497 cover transitions. These are finite
checks of the counting and arithmetic.

The conclusion concerns the signed integration to fixed
level $s$ with centered exterior output and variation on
the retained arguments. The range from $\lceil y^{4/3}\rceil$
to $\lceil y^6\rceil$ in Source (4) is still outside (1).
I assign no grade and make no formal verification or
mass-gap claim.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
