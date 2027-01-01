# Two actions of the quarter turn

This verifies the occupied character and the regular starting operation used by [the charge proof](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md#L29-L55) and [Short distance, equations (5)–(8)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L145-L190). The algebra on the occupied space and the algebra of ordered stencils have different generators. We spell out where the passage between them holds.

## 1. The occupied coefficient

Write $r$ for a reference bit string, $|r|$ for its number of ones, $u(r)=i^{|r|}$. For a matrix $A$ on bit strings set
$$
  \tau(A)_{rs}=u(r)A_{rs}\overline{u(s)}.
$$
The phase of the chosen reference drops out of conjugation. By the support of the actual signed flip matrix, $\tau(a^\dagger_j)=i a^\dagger_j$ and $\tau(a_j)=-i a_j$. This uses only the changed bit. Every other bit contributes a factor of one, including the bits responsible for the CAR sign. The map is multiplicative, commutes with adjoints and fixes all diagonal readings. The identities extend by linearity to arbitrary rows, including rows with both spin components. See [Fock](ColumnTwist/Fock.lean), [Power](ColumnTwist/Power.lean) and [FermionRow](ColumnTwist/FermionRow.lean).

Each one-body summand has opposite types, hence character one. Conjugation commutes with its exponential by continuity of the finite matrix homomorphism. The initial pair and the mass insertion each have character $-1$. [`heat_turn`](ColumnTwist/Rotation.lean) keeps both changes of sign. In particular setting the mass to zero does not turn the initial pair into a fixed operator.

Represent a list $v$ of occupied columns by
$$
  B_r(v)=a^\dagger(v_1)\cdots a^\dagger(v_k)
             |\emptyset\rangle\langle r|.
$$
The final matrix unit contributes $\overline{u(r)}$. Thus $\tau B_r(v)=i^k\overline{u(r)}B_r(v)$, even when a particular overlap coefficient vanishes. Choose the original reference `occupation` and take $v$ from any basis of the range of $(1+\operatorname{polarity}(H_W(U)))/2$. On `gaugeDensity r.beta U ≠ 0` the polarity squares to one. The trace of this idempotent is its rank, and the trace of the reference projection counts exactly the occupied bits. Applying `XuGap.OriginalMeasure.axial_index` gives
$$
       |\mathrm{occupation}|-\operatorname{rank}(U)=\nu(U).
$$
The sign is important. The character of the blade is $i^{-\nu}$, equal to one by [`LatticeLinks.four`](../overlap_lattice_links_20270101/). The argument extends to the span of the basis kets by linearity. See [Blade](ColumnTwist/Blade.lean), [Rank](ColumnTwist/Rank.lean) and [Sea](ColumnTwist/Sea.lean). Neither the choice of basis nor an overlap denominator appears in this implication.

## 2. Centered and ordered readings

Use the centered letters of [Words (1)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md#L24-L69). The first two spin slots transform by $i$ and the last two by $-i$. A full column has an additional term of opposite phase. [Centered](ColumnTwist/Centered.lean) and [Counter](ColumnTwist/Counter.lean) show that this term is nonzero at every slot. Hence one cannot rotate the full column as a centered letter.

Let $T$ be the letter action on the free observable algebra. The centered reading intertwines $T$ and $\tau$ as matrices. For the full reading $F$ use the ordered contact identity `PairedWords.contact_reading` twice. The product to the right of the insertion can be arbitrary. At the filled reference we obtain
$$
 \langle r|\tau(F(\mathrm{order}\,A))K|r\rangle
    =\langle r|F(\mathrm{order}\,(TA))K|r\rangle.
$$
Indeed write $K=\tau(\tau^{-1}K)$, remove the outer turn in the diagonal reading, use the centered identity, and put the turn back. This explains why the statement at the bra survives the operator counterexample. The site substitution commutes with the turn by `OrderedIndex.quarter_site` for the original link variables. See [AtBra](ColumnTwist/AtBra.lean).

For $K$ in the span above, the left side is the original reading. For an ordered product with pairwise disjoint supports use `PairedWords.split_order` to order the whole product before applying this argument. Only the product needs to have character $z$. If $z\ne1$, cancellation gives zero. See [Product](ColumnTwist/Product.lean) and [Original](ColumnTwist/Original.lean). A contact at coincidence defeats this inference for separately ordered factors, as shown in [the tests](TEST.md).

## 3. The flat comparison

We compute the contractions in [Phase (1)](../overlap_adjoint_20261205/overlap_current_phase_dec25.md#L18-L56) directly in the bit representation. For a vacant mode $a$ and an occupied mode $b$ multiply in a factor $1+X_{ab}a^\dagger_a a_b$. For other pairs the factor is one. Take the product over a list of distinct pairs. Every step has character one. A transfer has zero diagonal at the reference even with an arbitrary suffix $K$. In the two-letter reading the exact local identity is
$$
 \langle r|a^\dagger_i a_j a^\dagger_a a_b K|r\rangle
    ={\bf1}_{j=a}{\bf1}_{i=b}K_{rr}.
$$
The vacancy forces $j=a$ and the hole forces $i=b$ after the two CAR exchanges. The surviving term has positive sign. [Cross](ColumnTwist/Cross.lean), [Replace](ColumnTwist/Replace.lean) and [Ket](ColumnTwist/Ket.lean) give the recursion. The empty reading stays one, each off-diagonal entry is added once, and the initial diagonal is the reference projection. In reference-first coordinates the resulting two-letter matrix is
$$
 M=\begin{pmatrix}1&0\\ X&0\end{pmatrix}.
$$
[Graph](ColumnTwist/Graph.lean) proves this equality as well as the range formula. In row notation $y$ already contains the conjugation of the removal argument. The raw reading is $yMx$. For an idempotent $P$ with the same range, $PM=M$ and $MP=P$. Thus
$$
  yPM(1-P)x=y(M-P)x.
$$
The CAR scalar in the reversed projected order is $yP(1-P)x=0$. Two creations or two removals have reading zero by the character of the ket. See [Band](ColumnTwist/Band.lean) and [Flat](ColumnTwist/Flat.lean). Idempotence and equality of ranges suffice. The calculation on a transverse graph is independent of the rank argument on arbitrary gauge support.

## 4. The subtraction of disjoint pairs

In [`Stencil`](ColumnTwist/Law.lean) each differentiated fermion factor supplies row arguments. Use the projected pair of §3 and a prescribed curl covariance. A mixed pair has zero covariance. A nonzero pair has total phase one, since both members are curls or the two fermion types are opposite. This property is preserved by integrating the entries over a common measure. The equality for a forbidden entry only integrates zero. No nonzero integral is asserted to exist by this argument.

Write $W_C^a$ for [`start C a`](ColumnTwist/Pairs.lean). With the empty result allowed when $a=1$, its initial value is $a\,1$. For a head $p$ and a tail $l$ the rule is
$$
 W_C^a(pl)=pW_C^1(l)
    -\sum_{j}(-1)^{|l_j|_{\rm odd}\,\#\{\text{odd predecessors in }l\}}
          C(p,l_j) W_C^a(l\setminus j).
$$
Each pairing occurs once, classified by the fate of the head. A surviving head allows a completely contracted tail. A contracted head leaves the old requirement in force. This implements the nonempty prescription in Short distance (6) without throwing away an internal contraction. Deletion of a nonzero pair preserves the product of phases, so [`intertwine`](ColumnTwist/Twist.lean) follows by induction.

Doubled weights of both deleted factors are at least three. The filtration proof tracks a reserve of six on the remainder after subtraction of the input word. Consequently all pieces $m$ with $m+6>d$ on inputs of weight at most $d$ are unchanged. Rotation of the colours is a sum over all colour choices at the slots. Separate the two deleted colours from the surviving assignments before contracting. Their sum restores the original coefficient by invariance of $C$. Three identical diagonal copies satisfy this by the adjoint orthogonality identity. See [Filtered](ColumnTwist/Filtered.lean), [ColourCut](ColumnTwist/ColourCut.lean), [Gauge](ColumnTwist/Gauge.lean) and [Cover](ColumnTwist/Cover.lean).

## 5. Inversion and application

The single contraction with $p$ is an ordered sum of deletions with the same crossing signs. Two such operations exchange with the graded sign by [`exchange_partial`](ColumnTwist/Braiding.lean). Here it suffices that each covariance vanishes on mixed parity. Thus a single contraction passes through a full Wick operation by [`derivative_start`](ColumnTwist/Normal.lean). Apply that identity to the surviving head in the recursion. The terms contracting the head first and last combine to give $C+D$. [Inverse](ColumnTwist/Inverse.lean) proves
$$
 W_C^a W_D^b = W_{C+D}^a\qquad (a=1\ \Rightarrow\ b=1).
$$
The restriction on $a,b$ is sharp. Taking $D=-C$ and $a=b=0$ gives the identity on the nonempty space in either order. The same is true on the gauge-invariant space under the invariance hypothesis. [`basisChange`](ColumnTwist/Bijective.lean) packages this as a linear equivalence.

Finally take a single section $J$ from [#2822](../overlap_weight_turn_20270101/). For $W=W_C^0J$ the inverse gives injectivity. The section identity on homogeneous components and the reserve above give
$$
  [WV]_m=J(V_m)\quad(m+6>d,\ V\in\mathrm{Label.dim}\ d).
$$
This is a statement with a fixed representative before taking the Wick operation. No descent of an arbitrary subtraction through the classical quotient is required. [Family](ColumnTwist/Family.lean) keeps $J$ outside the quantifiers on the measures and stencils. [Supply](ColumnTwist/Supply.lean) substitutes this $W$ at the original site and applies §2. The matching inverse in Short distance (8) acts on different data and is a separate problem.
