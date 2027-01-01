# The ordered insertion with all incoming and outgoing coefficients

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Fix links and the complete auxiliary history.
The issue is which map acts **on the ket** before the first return
of a marked field. The filled bra determines a row. It does not
determine an operator.

We extend the [bare row argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2adf7bb8b7d886c0edc24597c5aeae568d426c48/n1/research/dot_actual_old_measured_gram_E1_physical_rows_and_same_fit_20270101/B1SourceOnly/PR2651-actual-ordered-bare-centered-row-original-raw-D-reentry-jan01.md)
to arbitrary intervening insertions. In particular this gives
a full matrix test for the microscopic contact prescription in
[Combined (4)](../overlap_adjoint_20261205/overlap_division_combined_dec25.md).
The distinction matters for the current acting on other marks and for
the starts in [Short distance (6)–(8)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).

## 1. The complete insertion

Use [Words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
with the [reference correction](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
and [Chain (1)–(5)](../overlap_adjoint_20261205/overlap_occupied_chain_dec24.md).
At width $h$ write
\[
 K=d_h C^{-1},\qquad Y=X-KX^\dagger,\qquad
 F_v(z)=\exp(z^TKz/2)\Phi(v;z),\qquad d_h=(1+h^{-1})/2 .
\]
This $h$ is the width, independent of any slot norm. Write
$[z_I]F_v=\langle r|Y_I v\rangle$ for increasing $I$, with
$r=\Omega_+$. Indeed, commute each adjoint to the left. Its only
contribution on an earlier $X_i$ from a later $Y_j$ is
$-K_{ji}=K_{ij}$, with the sign for the intervening slots.
The unpaired adjoint kills the bra. This proves the formula for
**every** ket. The map $v\mapsto F_v$ is invertible by stripping
the exponential and using the reversed adjoint basis.

Let $B$ be an ordered list of $m$ rows on these slots and $u$ a
new list of $m$ odd sources placed after $z$. In this section
coefficient extraction of the entire $u$ list means taking the
coefficient on the **right**, with all $z$ on the left. Then
\[
 \boxed{\quad F_{(BX)_1\cdots(BX)_m v}(z)=
 [u_1\cdots u_m]_{\rm right}\,
 e^{-z^TKB^Tu-u^TBKB^Tu/2} F_v(z+B^Tu).\quad}                        \tag{1}
\]
No bra or ket restriction beyond the definition of $F$ occurs.
In fact stripping both displayed contact terms leaves
$e^{z^TKz/2}\Phi(v;z+B^Tu)$. Expansion by exterior minors gives
(1), including repeated rows. Equivalently, on adding one slot to
the left of the ket use
\[
 F_{X_i v}= F_v\overleftarrow\partial_i+\sum_j K_{ij} F_v z_j,
 \qquad F_{Y_i v}= F_v\overleftarrow\partial_i .                   \tag{2}
\]
Right differentiation of the exponential supplies $-K_{ij}z_j$.
Compose (2) from the last letter to the first. This is a
representation of the insertion algebra on the complete density,
including the odd part. It uses source order. For a carried physical
ket the factor in field order is $\mathrm i$ per odd letter, with
the final parity rule of Chain §2.

**Necessity of the mixed term.** With only the internal $uu$ removal
and one slot $j$, the matrix would be $Y_j$. Test it with one prefix
$i$ and suffix $r$. The result is $K_{ij}$ in place of zero. Choose
a nonzero spin partner entry. Even though the filled bra on the
single slot agrees, the next coefficient already fails. More
generally the external exponential in (1) is uniquely forced if
the equality is required for all sublists and all kets with a
scalar multiplier common to sublists. Take $v=r$, so $\Phi=1$,
and compare the full polynomials. The same argument applies
for arbitrary gauge-dependent rows at fixed links.

## 2. Several physical marks and a retained history

For the original physical polynomial put the elementary variables
first and all the output variables second. At the fine input take
$K=C^{-1}$ and substitute $z=a^{1/2}V^T\eta$. Include the equation
and noise terms of [Joint](../overlap_adjoint_20261205/overlap_division_joint_dec24.md).
Keep the contraction of an equation with the new rows as a separate
term $F C^{-1} B^T$ in the original units, and remove it on the
centered test. Apply (1) with the full output row matrix $B=B_s$.
The result before extracting outputs is exactly
\[
 Z_{\rm c}\exp(a\eta^T V C^{-1}V^T\eta/2)
             \Phi(\Psi;a^{1/2}V^T\eta+B_s^Tu).
\]
In this restricted substitution alone the prefix need not be
complete. To test the outgoing state, keep **additional** arbitrary
independent prefix coordinates first, use (1), and only then
specialize them. Every outgoing matrix entry can thus be tested
before compressing the one-particle space.

If there are several centered blocks, concatenate their rows.
For two blocks $A,B$ in that order the exponent must include
$-u_A^T A K B^T u_B$. Induction inserts the entire earlier
prefix in the mixed term of (1). This cancels each edge once.
Separately ordering the two factors without this term leaves
$+A K B^T$ in source order. More generally, to retain some
uncentered tags, restore exactly their mutual contacts, including
all elementary contacts specified by the test. This is an identity
of coefficients before taking a logarithm, doing a collision fit
or dropping the scalar. There is no assertion that the products
of separately ordered fields agree at coincidence.

Across birth times use the actual chronological maps. If
$\Phi(\mathcal C v;z)=\Phi(v;S^Tz)$, then
$X_c\mathcal C=\mathcal C(SX)$ on the whole space by exterior
substitution. Pull each centered block back in its order. The rows
are precisely the composed rows of
[Birth §1](../overlap_adjoint_20261205/overlap_division_birth_dec25.md).
In an ordinary noisy reading the earlier contact propagates with
the actual row, as in Chain (5). Noise born after the earlier
insertion cannot contract with it. Thus pulling all rows back
and using just the fine $K$ for an **unsubtracted noisy pair**
would in general be wrong. The centered calculation strips
these noise contacts where present. Gauge scalars are taken on
the same history. A site color rotation or seam sign $G$ preserves
$K$, and the rotating slot map acts by the same color matrix
on $X,Y$. Consequently the formula commutes with moving the
local gauge action across the block with the corresponding row
change. This argument needs no closeness of two gauges.

## 3. A choice of representatives before the marked return

For the original column construction the following order is
essential. First use (1) at the physical source with all its
incident subtractions. Then expand the resulting product of $X$'s
as a stencil. Last apply the selected expansion. This specifies
representatives even where different terms have identical exterior
values. One cannot recover support labels from equality of vectors.

Here are details of the input to the three lists.

1. In [Fields (4)–(5)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md)
   expand each ordered difference path separately at fixed links,
   keeping its slot number, spin, color, transport, mask and sign.
   Insert independent commuting indeterminates on the possible
   row summands **before** forming both occurrences of $B$ in
   every covariance. The coefficient of one choice at every
   position in (1) gives the same ordered product for that
   very tuple, including a zero product. Keep the stencil
   record on an internal deletion until the cancellation has
   been performed. The proof is multilinearity in the distinct
   rows, even at identical numerical arguments. There is no
   splitting of a gauge integral in this operation.
2. The result at each tuple is a product of
   $P_+ J_{\rm spin} a^\dagger+P_-a$ with the prescribed weights.
   Distinct signed coordinates remain in their original order,
   with zero for a repeated centered coordinate. At the bare
   level this is exactly the left list of
   [Insertions §2](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md)
   and [Sites §2](../overlap_adjoint_20261205/overlap_division_sites_dec24.md).
   At an intermediate start use the masks and incoming ket of
   Birth and the same left order specified in
   [Columns §1](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
   The slot on this list is unprojected. It is centered.
   All weight factors stay outside the cancellation. No contact
   exponential has to be bounded on a volume of auxiliary test
   variables. It has canceled identically, including differentiated
   versions when the row depends smoothly on the links.
3. Append the two lists of
   [Regions §2](../overlap_adjoint_20261205/overlap_occupied_regions_dec24.md)
   with their own labels. Reduce the comparison word among
   itself as prescribed there. For the raw list the creation
   argument is the transpose of the selected $P_+J_{\rm spin}$
   row, the removal row is the selected $P_-$ row. Use
   [Rectangular (7)](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md)
   in this order. In particular a raw creation followed by
   a removal gives $y^\dagger Mx$ and the opposite order
   gives $y^\dagger(1-M)x$. An open occurrence keeps its
   species. Assign a fresh index for each selected summand of
   each open or contracted kernel. Expanding this finite
   multilinear expression gives one coefficient per ordered
   matching and summand choice with its original endpoints,
   multiplied by the sign moving paired slots together.
   The antisymmetrization in the comparison list is confined to
   that list. No scalar from a surplus $-KX^\dagger$ is sent
   into this operation. This follows at the input, before
   using a determinant or grouping supports, and holds at
   vanishing physical vacuum coefficient.

Thus each live occurrence on the new list has character $\mathrm i$
for positive spin and $-\mathrm i$ for negative spin. Every pair in
this matching consumes opposite characters. This also covers a
local number-preserving inverse gauge insertion expanded into
creations and removals in the prescribed order, with its neutral
total character. The other start in Short distance (7) still
uses the regular arguments with flat covariance $M-P$. In (8)
a raw column uses the construction above. A full unsubtracted
$Y$ in its place would fail the one-prefix test. This choice
uses the raw start of the actual stencils and requires no change
in the reading map or post-fit averaging.

The calculation supplies the insertion and its input to a marked
return. It does not prove the common-region estimates on all
successive returns, identify the entire fitted continuum map,
or authorize projecting an arbitrary individual reading onto
a charge. For the last issue see the downward-closed test in
[Charge equivariance §2](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md).
In particular a coincidence of two separately ordered physical
observables requires the mixed term of §2 to be accounted for in
the chosen scheme.
