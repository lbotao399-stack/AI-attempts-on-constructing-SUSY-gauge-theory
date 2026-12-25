# Resolving saturated contributions without division by a background Pfaffian

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [family (1)–(5)](overlap_mixed_family_dec25.md)
through **c3d485151fa175a16cd2a48dd0c94c2a56536b6a**,
[words (1)–(5)](overlap_occupied_words_dec24.md),
blob **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**
and [the actual bare insertion (2)](overlap_division_insertions_dec24.md).
We first describe the pointwise prescription for
**every** word, then resolve the index in the limit
of the elementary and observed gauge/gluino hierarchy.

## 1. The compulsory exterior factor

Use the paired basis of words §2 at the given links.
Let $r_+,r_-$ be the complex dimensions of the two
chiral parts of $\ker D$. Its mismatched lines are
the empty plus and filled minus pairs, respectively.
For a line $j$ write $\eta_{j,1},\eta_{j,2}$ for
the two components of the actual substituted source
on it, in the order of that basis. These arguments
include the ordinary rows and the $B_l$ rows before
any extraction. With $\sigma_j=+1$ for an empty plus
and $-1$ for a filled minus, the compulsory factor
in the centered polynomial is exactly
$$
          \prod_{\substack{j\\\mathrm{mismatched\ lines}}}
                      \sigma_j\,\eta_{j,1}\eta_{j,2}.                \tag{1}
$$
Indeed the local Berezin factor on $D=0$ is
$-\eta_{j,1}\eta_{j,2}/\operatorname{Pf}C_j$ in the
relative normalization of words §2. Removing or
restoring the internal contact does not change this
top form. The other isolated lines give one in
centered coordinates. On each mixed pair of lines
with parameters $c>0$ and $s=\sqrt{1-c^2}$, the
coefficients in increasing order are the empty
$c^2$, the mixed $csJ$ and the full $-s^2$, where
$J_{12}=1=-J_{21}$, $J_{11}=J_{22}=0$. Thus no
singular ratio enters even as a mixed block reaches
a mismatched endpoint.

Multiply this polynomial by the **whole**
exponential of insertions (2) and the indicated
subtractions. The equations have no separate
argument in (1), since $D$ kills the kernel.
The independent noises have no such argument
either. For given external slots the contribution
of (1) is a sum over distinct choices of
$r_++r_-$ slots for that factor. In increasing
order on each chosen sublist the coefficient is
the determinant of their restricted row matrix
against the ordered kernel basis, times the
product of $\sigma_j$. Multiply by the complementary
coefficient and the sign of moving the chosen
sublist to the front. This follows by expanding
the exterior product in (1). It gives zero for
insufficient slots or dependent restrictions,
also in the presence of extra accidental zero
pairs of opposite chiralities. Current, bilinear
and collision terms are linear combinations of
these same readings before integration. This
proves inclusion of every saturation pattern
in family (2), with its own sign and contact
prescription.

## 2. Resolving the index even after the physical limit

In this section use the full elementary and
auxiliary lists and all gauge arguments of family,
without the additional renormalized current or
bilinear labels. Write $\nu$ for the index
$r_+-r_-$ of words (5). For each integer $q$ one
can insert $\mathbf1_{\nu=q}$ in the **original**
integral. The result converges in the same variation
and distributional senses. In family (2) replace
the second factor by its orthogonal projection
onto the level-$s$ centered output monomials with
$$
                  \#\mathrm{plus}-\#\mathrm{minus}=q.              \tag{2}
$$
Project before evaluating any output rows. The
sector normalizer is still the same $\mathcal Z$.

To prove this, use [raw (2)–(3)](overlap_mixed_raw_dec25.md)
and [contacts (2)](overlap_spectrum_contacts_dec25.md)
before multiplication by the gauge tests. Their
errors are integrals of absolute norms, so the
indicator is allowed. At that point the leading
polynomial is $\widehat Z T$ on the same history,
$T=\Phi(v_t^{\rm hist};\zeta)$. All the elementary
contacts are now numerical in the output slots.
Words (5) and chirality preservation by every
substitution imply
$$
                \mathbf1_{\nu=q}\,\widehat Z T
                         =\widehat Z\,\operatorname{proj}_q T .     \tag{3}
$$
Subsequent transport to $s$ intertwines these
projections, since $B_{s,t}$ preserves chirality.
The projection is a contraction commuting with
the output gauge rotations. It can therefore
be taken **after** sewing (2) on the reduced
coefficient and after the variation limit in
density §3. In particular there is no application
of a gauge Fourier replacement to the index
indicator itself. For a fixed degree with $p$
output slots the leading answer vanishes if
$|q|>p$. More strongly, summing the norms of
the errors before (3) over disjoint sectors
costs just the same integral of the error norm.
At fixed $s$ only finitely many output projections
exist. Thus summing the sector limits gives the
unrestricted result.

## 3. Four same-Weyl bare rows

For four ordinary plus slots with only gauge
spectators, (1) implies that on a singular
configuration the only possible nonzero case
is $r_-=0$, $r_+=4$. Here one uses the multiple
of four condition of words (5). For minus slots
the two dimensions exchange. In that case there
is exactly the alternating four-row restriction
of §1 times the empty coefficient on the other
blocks. In particular the four-row term cannot
be estimated by first retaining the empty
coefficient on **all** blocks.

For the unmodified tree rows of
[profiles (2)–(3)](overlap_division_profiles_dec24.md)
on their unit ball, all four ordinary labels
must go into the centered term on that stratum.
With any gauge spectator bounded by one,
including additional conditional draws, the
absolute integral on $\nu=4$ of the plus
coefficient divided by $\mathcal Z$ is bounded by
$$
                     (C\,5^{9/10}a^{10^{-9}})^4 .                  \tag{4}
$$
Indeed there are no slots left for a fine or
noise contact. Apply profiles (3) directly with
$m=4$. The same estimate on $\nu=-4$ holds for
minus. This includes four unblocked physical
rows with $h=1$. In the unrestricted $h=1$
limit the ordinary birth matrix vanishes and
there are no equations. Hence the total
four-ordinary coefficient also goes to zero
by family (2). At fixed noisy widths the
ordinary birth Pfaffian in that formula must
still be kept in the total. With any further
gluino and equation spectators use the full
coefficient of family (2) and the projection
(2), without the four-slot simplification.

For four bare **auxiliary** rows the sector
answer is the degree-four evaluation on (2).
These rows do not use the microscopic tree
estimate (4). The projection result includes
the nonzero sum with $|q|=8$ on the unit torus
of [witness (4)](overlap_spectrum_witness_dec25.md)
by the very same extraction. Indeed the patterns
there are centered words of specified surplus.
Returning to whole raw words at those fixed
levels costs a vanishing error by raw (2).
This nonzero sum gives no separate assertion
of a nonzero limit for four specified rows.

With the additional current and pair labels
the result used here is the **total** coefficient
including (1). No projection of an integer
charge through the orientation matching or
spectral restriction on a nonzero singular
value is needed for that assertion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
