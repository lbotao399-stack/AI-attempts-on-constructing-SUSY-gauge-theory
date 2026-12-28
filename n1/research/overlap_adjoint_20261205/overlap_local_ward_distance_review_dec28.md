# Independent review of the Ward row at positive distance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 28 December 2026 UTC.

**Accept [Distance (1)–(6)](overlap_local_ward_distance_dec28.md)
under its cited hypotheses**, working-tree blob
**e2ebc0a658ad29f2ec5db2085a10679af877c004**.
I checked [LocalRead](overlap_local_ward_readings_dec28.md)
**e90368c5a4c856c79242d5b5336c6ac79f386690**, the other
17 local pins against main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent,
fixed orientation, all saturations and the original single
denominator. The period, sufficiently late output level
and positive physical margin are fixed.

## First joint occurrence

In each assignment of Block (2) just one positive factor
contains the pair at $v$. It has charge two modulo four.
Up to a first joint occurrence, the contribution using
this pair alone has no scalar. Its total over anchors
at level $r$ is bounded by Retained (3) at the radii of
Mixed, with the factor $H_r^{-3+10^{-9}}$.

For a nonempty selection at $s$ use $o$ as the label site
of **one** variable on the entire connected cover. Block
§2 permits this choice even if no selected letter is at
$o$. The estimate on the second moment uses its farthest
slot in that cover. The two positions persist under
taking parents, even on the step extracting a joint
number, by the support rule of Release §3 and Marks (2).
Each centered descendant block has radius at most half
its side in site units. Transporting the root and $v$
therefore gives the lower bound $c m_r-3$ in Distance §2
in the periodic maximum metric. A connected cover by
balls of radius $b_r$ spanning them costs at least
$(c m_r-3)/(2b_r+1)$ balls.

For the first push of the new product the marked
vertex bearing the old variable is unique in a
nonzero term. With the other hits at ratio at most
$1/2$, the extra choice in each rooted series costs
$$
 \sum_{\substack{u\ge1\\\mathrm{series\ orders}}}
                   u\,2^{1-u}=4.
$$
Use its incoming total in that place. The step polynomial
and the one ratio loss are bounded by $C y^C$ by Step.
No such loss is iterated over the remaining levels.
For a later first joint occurrence use Products (7)
with the same spare exponential on the exit cover.
After joining there is only one linear total to
propagate, with any number already extracted held
outside. The sum in (4) is bounded using
$$
 \sum_{\substack{t\le r<s\\\mathrm{levels}}}
       H_r^{-3+10^{-9}}e^{-c m_r/b_r}
 \le M^{-3+10^{-9}}
    \sum_{\substack{r\ge t\\\mathrm{levels}}}
        m_r^{3-10^{-9}}e^{-c m_r/b_r}.
$$
The series converges by LocalRead §3. A product
extracted alone, an empty selection and the case
without a join all retain the bound from $v$ at $t$.
For $k$ centered slots at $s$, the two selected
raw degrees there add to $2k$. After the square root the factor
$2^k/4^k$ pays the assignment sum, with the fixed
choice at $v$ absorbed into the constant. Also
$(3-10^{-9})/2>6/5$.

Normal ordering at $s$ can delete slots against
each other. A surviving adjoint gives its column of
$B_{t,s}$ on the left. No adjoint has to pass through
$v$ in this calculation. The original cover retains
$o$ after adjoining the displaced paths. Block §3
and Mixed §3 pay these paths before the kernel sums,
including the case of no surviving centered slots.
This proves the gain of (3).

## Common inspection and projected tests

For (5) the least gain among the three cases of
LocalRead (1) is $a^{4/5}$ before losses. When
$l=0$, the displacement bound of Networks §3 on
$B_s$ is uniform in colors and partners. Since
$m_s\ge\exp(y^\tau)$, a nonzero anticommutator with
a local multiplication requires a cover reaching at
least $c m_s$ in site units after including the
moves. The spare exponential then pays every fixed
power of $M$ from expanding these rows. For prescribed
multiplications at eligible sites the corresponding
distance is at least $T-C(1+y)-C y^b$, with $b$ of
Networks §2. Surviving prescribed columns compose
to $B_{t,s}B_s=B_t$. Retained (7) applies inside the
absolute integral. No raw adjoint is commuted
through the ordinary fine rows in this operation.

The cutoff $C T$ on $m_r$ is sufficient for all
summed local stencils at once. In particular on
descendants that contribute to the row the same
first eligible site and the same product of inspections
work for every local summand. For (2) the single
prescribed coordinate belongs to the fixed list.
In Release (5) first group the entire set of descendants
of each site at $s$. The error in Networks (2) admits
the polynomial cost of expanding the local stencils
as additional singlets. The remaining regular action
of Release §3 and the fixed outcome tensors are common
to all these expansions. Linearity now reconstructs
the local rows on each history before the absolute
bound. Taking the sum of absolute values over local
positions here would lose (5).

For $\gamma=1/100$ the short interval contributes
at most $M^{4\gamma}$ descendants per initial site
per level. Release (4) with the larger threshold and
the extra fixed windows costs only $C_\epsilon M^\epsilon$
after summing levels. At $s=N$ the cap of Retained (1)
is $M/m_t$ and the shifted slots remain physically
separated from $v$. Hence the gains in (6) apply
there as well. The available exponents satisfy
$$
 \begin{aligned}
 \frac45-\frac12-4\gamma&=\frac{13}{50}
                              =\frac15+\frac3{50},\\
 \frac65-\frac12-4\gamma&=\frac{33}{50}
                              =\frac12+\frac4{25}.
 \end{aligned}
$$
For $m_s/m_r>M^\gamma$ the interval of failures
ending just before $s$ has logarithmic length at
least $(\gamma/2)\log M$ up to the two end jumps,
with $m_l\ge M^{\gamma/2}$ there. Step (3) bounds
each jump and Flags (1) pays all fixed polynomial
losses, also on the last all-failed term.

Finally the original marginal after each Haar
removal is that of the full sum. Source §2 only
needs to exclude the fixed number of additional
stencils in each term of the error. Under site
rotations each local color contraction is a singlet,
including the induced action on the output column.
Consequently the component partitions in Networks
§4 are fixed independently of the local positions.
The pointwise outcome sum bound survives integration
over the rotations. This gives full variation on
the specified singlet windows and the stated
projected variation on the graph.

I checked the centered parent distance inequality
on 456960 ordered pairs on periodic lines, the
first clean identity on 8191 binary lists and
the assignment counts through degree 128 in exact
arithmetic. These checks supplement the proof.
The acceptance excludes direct elementary deletions
and tests indexing the summed local positions.
It yields no spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
