# The measured centered source at arbitrary order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Use [Probes](probes.md). Take any finite list of ordinary
rows in [Hybrid §2](../overlap_adjoint_20261205/overlap_spectrum_hybrid_dec25.md), with
[Profiles (2)](../overlap_adjoint_20261205/overlap_division_profiles_dec24.md), including
different widths, local rows, fixed anchors and the allowed
rays. Put $\epsilon=10^{-9}$. We claim that for $k\ge1$

$$
      [\,\|T^m_{I,t}\|\,]_m
           \le [C a^\epsilon(1+k)^{9/10}]^k .                       \tag{1}
$$

As in Hybrid one may multiply the left side by any fixed
power of $K_t$ by increasing the onset. We give a different
count of incidences. The need for it comes from the single-site
scalar discussed in Probes. Its proof only gives a gain to a
short distance. We will use that gain on isolated sites only.

## 1. Passage with the mass present

We use the conditional integrations in
[Conditional §3](../overlap_adjoint_20261205/overlap_division_conditional_dec25.md)
on an isolated monotone stretch of length $H$, with
$k\le a^{-10^{-6}}$ original coordinates. In this range
one can still take
$b'=\lceil400 k\log(1/a)/\log y\rceil$ segments and obtain
$K_t a^{8k}$ in the signed estimate before restoring
site factors. Here are the details for growing $k$.

In [Bonds §§2–6](../overlap_adjoint_20261205/overlap_division_bonds_dec24.md) use the
paired bound [Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) in place of
[Retained (2)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
The first family, containing the original coordinates,
needs **zero** lengths, with the original
$(1+k)^{-13/50}$ weights if necessary. Alternatively
for this zero-length family use weights $(1+k)^{-1}$.
Their total hit is then no larger than the single
weight-one bound. This alternative costs at most
$(1+k)^{k/2}$ after the square roots and we use it below.
All the additional derivative and flag sites of Bonds
form bounded groups, at distance at least $a^{-1/100}$
after its prescribed displacements. Their number is at
most $3b'$ up to a fixed factor, below $a^{-1/1000}$.
On the separated derivative pairs keep only the site
lengths of Bonds, with $l^{l_i}\le y$.

For precision the marked induction here is
[Sites (4)–(6)](../overlap_adjoint_20261205/overlap_division_sites_dec24.md) with
[Links (1)](../mass_gap_d01_vanishing_sea_mass_20261229/links.md). The single-site term with
no other probes and positive mass degree costs at the
current radius at most
$$
       Q\rho\, y^{-4\epsilon/5}
          l^{\alpha\min(r,l_i)-(3-\epsilon)r},\qquad
                           \alpha=3-2\epsilon .
$$
Indeed root at that site and use the pure mass hit
$Q\rho a l^r$ of Probes, also when forming a scalar.
Charging all its missing radius costs at most $y^\alpha$.
The groups beyond the first have the original
[Sites §4](../overlap_adjoint_20261205/overlap_division_sites_dec24.md) hit sum. At scales
below a fixed fraction of their separation count only
one group near a given parent. Later one may count even
all $O(a^{-1/1000})$ groups against
$l^{-(3-\epsilon)r}y^\alpha$ and the cover polynomial.
The pure mass hit is $o(y^{-D})$ for any fixed $D$.
On multiple-site supports use Sites (6) unchanged.
One may pay the total extracted numbers by a fixed
factor per initial label as in Retained, including
the indicators of prescribed failures. Flag costs
remain those of Retained §2 and Bonds. This proof is
uniform in the number of groups. In particular we
do not use a bound with an unspecified constant
depending on $k$ from a fixed-degree passage result.

In the differentiation of the true polynomial use
[Links §2](../mass_gap_d01_vanishing_sea_mass_20261229/links.md). The added local term in the
equation is proportional to $m$, a differentiated
matrix is $(1-m)$ times the old derivative, and the
extra cost $C y^{2\epsilon}m$ times the size of the
separated derivative box is absorbed in the slack of
$y^{-1/16}$. The factor $1-m$ occurs with its absolute
value at most one. The contour and equation tails in
Bonds use $k+b'\le a^{-1/2000}$ and the original
nonsparse bound with the zero lengths. Even the extra
$O(k\log(1+k))$ in its logarithm fits in the exponential
tail retained there. The mean and failure alternatives
are those of the conditional **gauge** density. Thus,
after restoring the actual probabilities, the segment
sum costs at most
$$
    K_t (C y^C(1+k))^k y^{-b'/32}
        \le K_t a^{8k}.
$$
The complete-row evaluation costs its norm only once.
Multipliers on the complement are allowed. No such
multiplier can depend on a selected bond.

## 2. A directed count without a long site estimate

First estimate the signed reading by $\xi_t$ for
$k\le a^{-10^{-6}}$. Fix all path roots and widths
as in Profiles §2. The gauge at a single unmatched
root kills that term, since the local rows are
singlets, the sea is invariant and $\xi_t$ pairs
complete lines. The remaining absolute weight sum
for fixed widths is at most $k^k$. Each path now
has an independent uniform endpoint in its box,
with prefactor at most $C a^{1/2}h_i^2$ times the
original fixed profile constants. For rays use the
fixed lifted boxes of Hybrid, extending by zero.
Upper bounds may absorb powers of $d+1$.

Call an endpoint obstructed if its path has length
at least $10H$, it is farther than $10H$ from
all other paths, and a local row has a site within
$10H$ of it. Use lattice one-distance with the
original short lifts. Distance constants can be
increased by a fixed factor to contain a local
stencil. Partition as follows, before absolute values.

* For each long path this far from the other paths,
  either its ball contains no local site, or choose
  the first such local row in the list. If any ball
  is empty, expand all sites. Use §1 on the segment
  from $H$ to $2H$ steps back from that endpoint.
  It misses all other supports and occurs once. Even
  expanding all local sites and path ends costs at
  most $(Q(1+d)^C a^{-3/2})^k$ apart from the
  root and width sums.
* Otherwise expand the distinct local rows chosen
  at the obstructed endpoints. If necessary use a
  ball of radius $4H$ for this test with $10H$ as
  the isolation threshold. These smaller balls are
  disjoint, still contain every local site that
  could affect the segment, and give precisely the
  same alternative. We use the smaller balls.
  Each chosen row costs at most $Q a^{5/2}H^4$.
  The first-choice restrictions on other rows are
  deterministic site exclusions, so all remaining
  local rows stay **summed** inside Probes (1).
  No site probability for the associated path is
  needed. The cost per path and its chosen local
  row is at most $Q(1+d)^C a^{4/5}$.
  Each remaining local row gains $a^{2/5}$.
  The chosen local sites are additional specified
  sites in Probes (1).

For each other endpoint there are now only the
following alternatives. Use the first applicable,
and choose the first witness if needed. The probability
bounds below condition on one other path or just the
fixed root data.

1. If another **endpoint** is within $2R$, use the
   probability bound $\min(1,C(R/h_i)^4)$.
2. Otherwise it is a designated site in Probes (1).
   Its distance to a chosen local site is at least
   $2R-4H\ge R$. Either its length is below $10H$
   or it is within $10H$ of another **path**.
   Both alternatives cost at most
   $\min(1,C(H/h_i)^3)$. Indeed the short case
   is a ball and the other path has length $O(h_i)$
   in the enlarged box for $h_i\ge H$, by coordinate
   monotonicity. Its $10H$ neighborhood has at most
   $C h_i H^3$ sites there. Only boundedly many
   lifts occur.

Direct a pointer to the chosen other endpoint or path.
A short condition has a fixed target. Write $p_i$ for
the corresponding probability bounds. The cost of
their intersection is at most $\prod_i p_i^{1/2}$.
To prove this, in each directed cycle delete the
condition with **largest** $p_i$. Its probability
bound is at least the square root of the product
of the bounds in that cycle, since cycles have
length at least two. Sum the remaining free leaves
first, conditioning on each target before summing
it. Vertices with no condition have cost one.
The estimate holds for unequal widths. Negative
exclusions defining the alternatives can be dropped
after the norm estimate at the specified sites.

Consequently the endpoint prices in the two cases are
bounded respectively by
$$
 \begin{aligned}
 C a^{1/2}h_i^2\min(1,(R/h_i)^2)
       &\le C a^{1/4},\\
 C a^{1/2}h_i^2 \min(1,(H/h_i)^{3/2})a^{1/10}
       &\le C(1+d)^{1/2}a^{1/40}.
 \end{aligned}                                                     \tag{2}
$$
The second line uses $h_i\le C(1+d)/a$. It is
here that the **short** isolated gain suffices.
The proof did not use Probes on the set of close
pairs with a gain for either member.

Choices of roots after the Haar test, witnesses,
obstructions, spins, components, widths and the
cost in Probes (1) are bounded together by
$[Q(1+d)^C(1+k)^{10}]^k$. Indeed there is one
partition, at most one pointer or chosen local row
per path and a bounded number of types per position,
in addition to the power two in Probes. For a short
path of zero length the fixed-root case still applies.
Since $10/10^6<1/40-1/100$, the signed estimate is
at most $K_t (C a^{1/100})^k$. For
$k\le a^{-10^{-6}}/2$ apply it on the two lists of
paired rows in [Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) then take
square roots. Each paired list has at most $2k$
positions. Its partners use the same class of rows.
Empty factors cost at most $K_t$. This proves (1)
in the stated small range, with slack.

## 3. The rest of the series

For $k>a^{-10^{-6}}/2$ there is a direct estimate
special to this **positive** sea. All input rows
have norm at most $Q\sqrt a$ by the counting norm
of Profiles §4. The output has $p=12 V_t$ coordinates.
Even the crude $\exp(C_d(1+n)^C)$ bound on the
norm of one output row suffices here, by multiplying
the finite step bounds. On a fixed gauge history
divide by the positive $p_m$. In each of the $2^p$
components count pairings with the matrix of
[Source (3)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). There are at most
$(k+p)^{(k+p)/2}$, each slot charging its row norm
divided by $\sqrt m$. Integrate the one common $p_m$.
The output cost including the choice of subset and
the extra pairing count is at most
$\exp(C_d(1+n)^C+C p\log(2+k))$, enlarging $C$
since $p\le C_d(1+n)^C$. Its $k$-th root is bounded
in this range. The remaining bound per input is
$C Q (1+k)^{1/2}\rho^{-1/2}$. For any fixed
$\eta>0$, $Q\rho^{-1/2}\le a^{-\eta}$ eventually.
Take $\eta=10^{-8}$. The extra power $2/5$ of
$1+k$ pays this and leaves more than $a^\epsilon$.
This proves (1), with the specified fixed factors
of $K_t$ also allowed. This last argument would
fail on a regulator with exact zero sea mass.
