# Independent review of the mixed inspection estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Mixed (1)–(4)](overlap_reconstruction_windows_dec27.md)
under its cited hypotheses**, working-tree blob
**fa426851e80e9e05ddf72b0c772392007ab00435**.
I verified the 14 local pins against the two working-tree
inputs Block and Flags and main
**39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**, and the
November PDF pin **693327be07b624cd7c98344da10f6c6bab533fbb**.
I previously reviewed Block and Flags.

Keep one massless adjoint SU(2) Majorana half-overlap, periodic
gauge, four antiperiodic spin axes, smooth collar, trivial center,
zero angle, positive exponent, fixed orientation, all saturations
and the original vacuum denominator.

At the inspected levels $x_r\ge c y^\tau$, the logarithm of
$S_r^{3/2}/(1+\log y)^A$ is bounded below eventually by
$$
 \tfrac32(\log\log y+\log(\tau/2))^2-A\log(1+\log y).
$$
It tends to infinity for each fixed $A$. This suffices for the
polynomial site counts and the sum of the additions in Flags (6).

On each original history the real rows of $B_s$ and $B_t$
use one occupied vector. The positive expansion of Block (2)
therefore applies jointly. Keep one label per microscopic pair.
At their radii $y^{-8}$ the bounded list costs at most $y^{-6}$
through the cut, including the accumulated scalars. Adding the
one raw product there preserves the three-list matching rule.
The older increments enter the other hits at this small cost.
No partition of the new slots or estimate on a product of
independent histories is involved.

I checked the charge-two part separately. In Flags (3) the new
unmarked contribution is neutral. A term of charge two has an
incident charged increment, also when several components join.
Mark this occurrence as in the telescoped difference in Flags
(5). At radius one its cost at most doubles. The reserved seed
gain pays for the increased radius. The linear, nonlinear and
inspection contributions to its multiplier are bounded by
$$
 2 C_j L_r^{-3}+p_{r-1}x_r^{-1/4}+2e^{-S_r^{3/2}}
 \le L_r^{-14/5}
$$
after ratio choice and delay. A previously extracted scalar
cannot carry this charge. An odd combined pair count therefore
retains $(m_tL_s/m_s)^{14/5}$ before Cauchy–Schwarz. Each factor
uses the same failure indicators. The assignment count costs at
most $2^{k+|I|}$, with $4^{-k}$ available from (3).

In [Substitution (4)](overlap_occupied_chain_dec24.md) an adjoint
acts by **right** exterior multiplication. Order the adjoints at
$s$ first. A microscopic adjoint crossing a pulled-back letter
has the actual $B_s$ entry for its contraction and a minus sign
for the interchange. A survivor multiplies by its $B_t$ column.
Each deletion preserves total parity. For odd parity either the
centered list supplies $7/5$ or a surviving column supplies
$5/2-1/10=12/5$. The spare decay, $h_s\ge4D_0$ and the numerical
row majorants with displacement costs pay for both orderings and
$2^{-k}$ in (2).

I compared 50,224 exact integer two-stage exterior evaluations
with the ordered reduction, including repeated coordinates and
a rank-deficient rectangular map. This tests signs only.
The estimate fixes the period, output and microscopic count.
It supplies neither unrestricted E07.2 nor a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
