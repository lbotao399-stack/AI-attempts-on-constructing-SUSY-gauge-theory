# Selection from separated measurements

## A fixed lattice

Let $Q$ act on labels, $T$ on derivative families and $\tau$ on the lattice letters. The first two spin components acquire the factor $i$, the last two $-i$, and curvature is fixed. At period index $i$ and cutoff $N$ of the given trajectory write $b$ for the **zero-mass** ordered expectation of one free polynomial. It includes the ordering operation and the original denominator. Write $s_j$ for smearing family $F_j$ against test $f_j$. Use the multilinear form
\[
 M_f(F)=b\left(\prod_{j=1}^k (s_j-b(s_j)1)\right).
\]
The product keeps the specified order. Here $b$ on the product orders the whole product. This formula is a useful multilinear form even before the stencils separate. We identify it with the ordered correlation only after separation.

[Source](NullTwist/Source.lean) and [Array](NullTwist/Array.lean) prove smearing, centering and slot linearity on the actual finite integration domain. The index theorem [#2815](../overlap_lattice_links_20270101/) gives $b(\tau P)=b(P)$, including for the one-field terms. Thus the turned centred insertion is $\tau(s_j-b(s_j)1)$. Multiplicativity of the letter map **before ordering** now gives
\[
 M_f(TF)=M_f(F),\qquad M_f((z_jF_j)_j)=\Big(\prod_j z_j\Big) M_f(F).
\]
See [Turning](NullTwist/Turning.lean). These identities require no interchange of order and multiplication.

## An error tested in one slot

Write $d\simeq0$ when for every $\epsilon>0$ and every sufficiently late period index $i$, all sufficiently late cutoffs $N$ satisfy $|d(i,N)|<\epsilon$. The cutoff threshold can depend on $i$. This property passes to the two strictly increasing selections in the original statement. It need not imply existence of a cutoff limit at each $i$.

For a linear space $A$ of families let $Z_A$ consist of all families $x$ such that for every fixed length, separated tuple of smooth compact tests, chosen slot $j$ and tuple of spectators from $A$,
\[
 M_f(F[j\gets x])\simeq0 .
\]
The test of $x$ does not require that $x$ belong to $A$. By multilinearity $Z_A$ is linear. It decreases under enlargement of $A$. If $TA\subset A$ then $TZ_A=Z_A$. Indeed turn the other slots backwards by $T^3$ and use the joint identity above. The fourth power is the identity. See [Vanishing](NullTwist/Vanishing.lean) and [Invariant](NullTwist/Invariant.lean).

Given $F_j,TF_j\in A$ and $TF_j-z_jF_j\in Z_A$, replace $TF_j$ by $z_jF_j$ one at a time. Each mixed word still has all its spectators in $A$. The finite telescoping sum proves
\[
 \left(1-\prod_jz_j\right) M_f(F)\simeq0 .
\]
The number of replacements is fixed before taking either limit. For a nontrivial product of phases the scalar factor is invertible. This is [`weighted` and `nontrivial`](NullTwist/Selection.lean). For a word with disjoint compact test supports the stencil bound of [#2789](../overlap_ordered_index_20270101/) eventually makes all cross contacts vanish. At this stage $M_f$ is precisely the product of the separately ordered centred fields under the original expectation. [Separated](NullTwist/Separated.lean) implements that step with the same mass and the same one-field means.

For $z^4=1$ set $P_z=I+z^3Q+z^2Q^2+zQ^3$. On the original map $R=o.R0$ use $F=R(P_zW)$, $W\in G$. The hypothesis `compatible` says
\[
 T R(P_z W)-z R(P_z W)\in Z_A .
\]
[Tests](NullTwist/Tests.lean) takes $A$ stable and containing these families. This gives the original `ChargeTwo` for product $-1$, after pullback to any allowed selection. It also gives vanishing before selection for every fixed nontrivial product. The proof of `physical` uses the existing one-map, contact, many-field and mass comparison inputs to reach the original invariant. It does not use a gap or a continuum sector to prove the charge test.

## Why the average is legitimate modulo a specified space

Take a $T$-stable error space $Z$ and suppose $G$ spans. The projected generators span because $\sum_z P_z=4I$. Consequently the tests modulo $Z$ are equivalent to $TR-RQ$ taking values in $Z$. For $C(R)=TRQ^3$, this means $C(R)-R$ has values in $Z$. Successive conjugation and addition give the same conclusion for
\[
 \overline R=\tfrac14(R+C(R)+C^2(R)+C^3(R)).
\]
Conversely, $T\overline R=\overline R Q$. If $\overline R-R$ takes values in $Z$, subtract the two errors after applying the respective turns. This gives the projected tests again. [Spanning](NullTwist/Spanning.lean) and [Average](NullTwist/Average.lean) apply the same result to $Z_A$ and to the spaces in the [representative proof](REPRESENTATIVES.md). A change by $Z_A$ alone gives no permission to carry coincident contact estimates to the averaged map.

## The plain field in the notes

[Contact](NullTwist/Contact.lean) uses the actual mass-zero plain map $R_p$ and ordered map $R_s$. With the existing one-map, lower-contact and many-field hypotheses, their separated correlations differ by a quantity tending to zero in the inner limit. Replacing just one label $V$ therefore sends
\[
 R_p V \in \mathrm{OneMap.null}(\operatorname{ran}R_p)
 \quad\Longrightarrow\quad
 R_s V \in Z_{\operatorname{ran}R_s}.
\]
Choose preimages of the finitely many spectator families in the ordered range and use these very labels on the plain side. The [converse](NullTwist/Transfer.lean) additionally takes existence of the iterated plain limits. A vanishing two-stage bound by itself supplies no such limit.

There is a useful case in which stability of the entire ordered range is unnecessary. For each projected generator $V=P_z W$ let $L$ be a label whose ordered family has exactly the same exterior value as $T R_s V$ at every site, cutoff and gauge field. Suppose $R_p(L-zV)$ is null on the plain range. Replace the turned slots by their representatives $R_s L$ using exact exterior equality. Telescope from $R_s L$ to $zR_sV$ inside the ordered range using the implication just proved. The same phase argument applies. [Represented](NullTwist/Represented.lean) proves the result. Finding such labels and proving the required null estimates for the interacting theory are additional tasks.
