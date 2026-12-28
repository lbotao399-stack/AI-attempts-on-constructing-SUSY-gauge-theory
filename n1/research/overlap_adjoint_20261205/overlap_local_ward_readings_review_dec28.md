# Independent review of local rows and output multiplications

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 28 December 2026 UTC.

**Accept [Readings (1)–(5)](overlap_local_ward_readings_dec28.md)
under its cited hypotheses**, working-tree blob
**e90368c5a4c856c79242d5b5336c6ac79f386690**.
I checked the 18 local pins against main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
zero angle, trivial imposed center, positive exponent,
fixed orientation, all saturations and the original single
denominator. The period and sufficiently late output level
are fixed. The absolute norm is taken before averaging the
history, after forming each prescribed row.

## The missing line

For a nonzero chiral output row $e$, use the paired output
frame of §2. In this frame exterior multiplication by
$e\zeta$ retains the empty line and the single partner.
Let $P_0,P_1$ be the two complete sums in that section.
For each assignment $A$ of the prescribed pairs and its
complement $A^c$, the empty line contributes at most
$P_0(A)P_0(A^c)$ to the square bound. For the partner
adjoin one more row to Square (1) and sum both of its
singleton choices. The two further contributions are
$$
 P_1(A)P_0(A^c)+P_0(A)P_1(A^c).
$$
The other output lines use Reading (1), permitting
double occupations. Adding one further nonnegative
$P_0(A)P_0(A^c)$ gives the two products with a full
reading in (2). The completion sign squares to one.
Thus $P_t(A;e)=\|e\|^2P_0(A)$ before averaging.
Taking square roots gives (2). The zero row is immediate.
One never needs equality of the two single occupations
with the prescribed coordinates held fixed.

Each adjoint acts by right multiplication since
$X\Omega_+=0$ by Operators (1). For $f=FC^{-1}$
and its partner $f'$ the raw order is consequently
$\sigma(f'X^\dagger)(fX^\dagger)$ **to the left**
of the fine centered pairs. Substitution (4) gives
the rows $fB_s^T,f'B_s^T$ at the cut. Their
anticommutators with every new selected coordinate
and its partner vanish by the specified disjoint
site supports, also after the color enlargement.
There is no analogous interchange through the
other fine pairs. Sum colors in each positive
factor separately. Both assignments in (2) use
the same links and conditional draws.

## Propagation and numbers

The radii in §3 leave the site exponents
$$
 \frac52-\frac25=\frac{21}{10},\qquad
 \frac52-\frac95=\frac32-\frac45
        =\frac65-\frac12=\frac7{10}.
$$
The last difference uses Force §2 on the linear
insertion divided by $M^{6/5}$. The local Borel
coefficients use the union of held arguments in
Local §2. Overlapping failed copies keep one gain
as in Force §3 and Mask §4. At degree $j$ the linear
growth in Local (4) fits $L^{3j/5}/2$, since
even degree starts at two. For $p\ge2$ marked parts
the exponent of the common bound $Q$ is $2j-p$.
The reserve $p-1$ pays Products (7) at that step.
The smallest exponent after $H_r\le C_t/a$ is
$7/10-3/5=1/10>1/11$. This allows the stated hits.

For at least two ordinary directions with $l\ge2$,
the first possible number costs
$$
  (d/a)^4 H_r^{-4} a^{21/5}H_r^{6/5}
       =d^4 a^{1/5} H_r^{-14/5}
$$
apart from powers of $Q$. At $l=1$ the single pair
has charge two modulo four, as does the pair of
adjoints at $l=0$ and the pair of the linear
insertion alone. A mixed number need not vanish.
Marks (2) preserves both ancestral supports on
extraction. Their fixed physical separation costs
$e^{-c m_r/b_r}$ on the joined cover, summable
even with the count $(d/a_r)^4$. The extracted
numbers stay outside the next transfer.

## Prescribed coordinates and cut

For a term carrying a prescribed fine pair, sum one
distinguished occurrence over all anchors, with no
child multiplicity. The other occurrences use hits.
The linear cost is at most $1/4$ and Step (4) pays
the nonlinear terms at the decreased radii. At the
connected cover at $s$, insert each selected product
as **one** variable. The first push in Mixed (3)
needs no inspection events. The inputs from above
are now on the exponent and packing lists. Their hit
$y^{-8}+a^{1/11}$ preserves the three rooted series
of Block §2. Thus (4) has just one scale polynomial.
For $k$ centered coordinates the selected raw
degrees in the two factors add to $2k$. Taking
square roots and summing the assignments costs
$$
 2^k\left(\frac{h_s}{4D_0}\right)^k
      =\left(\frac{h_s}{2D_0}\right)^k .
$$
No scale polynomial per coordinate occurs. The
pre-ratio choice of $D_0$ and the connected cover
are those of Block.

With a single separated prescribed fine coordinate
and neither optional insertion, its pair has no
scalar until a first joint occurrence. Retained (3)
applies to this pair alone up to that step.
Using $H_r=M/m_r$, the remaining series after
extracting $M^{-3+10^{-9}}$ is bounded by
$$
 \sum_{\substack{r\ge t\\\mathrm{levels}}}
       m_r^{3-10^{-9}}e^{-c m_r/b_r}<\infty .
$$
This includes the allocation with both adjoints
in the same factor. The square root gives
$(3-10^{-9})/2>7/5$, sufficient after the fixed
powers of $Q$. No second separated gain is used.

I checked 160 omitted-line calculations on eight
fermion coordinates in exact Gaussian integers.
Both single-line allocations contributed in 46
cases. In 31 cases the left side was nonzero
with zero vacuum coefficient. All 600 ordered
adjoint-pair evaluations agreed with completion.
I also checked the exponent and assignment counts
through degree 128. These tests supplement the
proof. The two versions in §1 are alternatives.
The acceptance gives no estimate for an unrestricted
overlap of the linear root with the local supports,
no decay of the isolated multiplication row in
operator norm and no spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
