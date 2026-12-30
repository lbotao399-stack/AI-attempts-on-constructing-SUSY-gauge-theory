# Ordered Majorana coefficients from the finite Fock matrices

This local supplier addresses [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`. Existing D11 and A09 inputs are described in [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907) and [#936](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/936). Renko6626 is the human operator. The maintainer owns [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639). This branch adds only `n1/research/overlap_formal_center_sector_20261230/actual_pf_client/`. [RUN.md](RUN.md) gives immutable inputs, build scope, failures, reproduction, review and integration guidance. The ZIP receipt identifies the output commit and trees. All research here is finite and carries no assessment action.

## Main result on the assembled port

[Wilson.lean](Wilson.lean), [LatticeClient.lean](LatticeClient.lean) and [LinkSigns.lean](LinkSigns.lean) use the original Lean 4.32 YM modules. The entry point is **`Actual1655.Physical.adjoint_client`**. For every positive equal even side, fine fundamental background $U$ satisfying the port's adjoint `PlaqBound matter U (1/60)`, site numbering, ordered list of fixed port-basis covectors with $12N^4=2d+b$, either source convention, and complex $m$, it proves all three statements below.

1. The actual `YM.CF.Fock.pf` on the transported mass matrix supplies the sibling's `Majorana1655.LaplaceInput`.
2. The original `pairWave` acted on by the ordered `create` operators has the stated top coefficient as a finite polynomial. The statement includes zero mass and singular backgrounds.
3. The source-free top coefficient at mass one is $+1$.

The proof derives the Wilson intertwiner, skewness and charge entries from the SU(2) port. `Physical.seams_def` identifies all four seam positions with `Lat.anticut`. `Physical.index` transports the lattice, spin, singleton and color coordinates bijectively. The theorem takes any **site** numbering, keeping the internal order and applying the same map to every row. `Physical.numbering` supplies one witness. The witness is a cardinality equivalence. Supply the intended residue enumeration for comparison with explicitly labeled data.

**Link signs.** `Physical.center_walk` and `center_cap` prove equality for the represented transports and equivalence of the adjoint caps after arbitrary binary link signs. `center_wave` identifies the entire ordered wave and `center_coefficients` identifies its supplier expansion for fixed port-basis rows. These statements use `SU.central_matter`. They assert no equality between inequivalent twisted partition functions. The two-form background, fundamental gauge weight and probes are separate inputs.

## Claim

For a finite ordered set of complex coordinates, let $A,C$ be skew under ordinary transpose. Write
$$
 M_m=A+m(C-A),\quad
 Q(M)=\tfrac12\sum_{i,j} M_{ij}u_i u_j,\qquad
 p(M)=\sum_{k=0}^{|I|}\frac{Q(M)^k}{k!}\,|\varnothing\rangle.
$$
Here $u_i$ inserts at the left of an exterior word. Its sign is the parity of the number of smaller occupied slots. The positive exponent and the coefficient of the increasing top word fix the orientation. There is a single Majorana Pfaffian. The coefficient of the empty word is 1 for every $M$. The source-free integral is the **top** coefficient of $p(M)$, and can vanish.

Take $b$ ordered covectors $r_i$, write $u(r)=\sum_i r_i u_i$ with no complex conjugation, and extract the coefficient on an increasing list $X$ of $2d+b$ coordinates. Field order uses $u(r_1)\cdots u(r_b)p(M_m)$. For odd source variables on the left, multiply by $(-1)^{\binom b2}$. Let $L_j$ be the signed sum of matchings using exactly $j$ entries from $C$ and $d-j$ from $A$ after the chosen fields are removed. In code this is the exact supplier's `saturation (numerator left A C d rs xs) (unitAt j)`. Then the ordered coefficient is
$$
   \sum_{j=0}^{d} L_j m^j(1-m)^{d-j}.
$$
The $L_j$ already sum over the choices. No extra binomial factor occurs. At $m=0$ and $m=1$ this gives $L_0$ and $L_d$. The linear coefficient is $L_1-dL_0$. A row count exceeding the occupied size or having opposite parity yields zero. A leading pair of equal rows gives zero, and interchanging the first two fields negates the coefficient. No value is divided by the vacuum.

## From the matrix to the supplier

* [Signs.lean](Signs.lean) proves the deletion sign and the reindexing of `Majorana1655.choices`. Strict increase is essential. Each list deletion has precisely the rank sign in the corresponding Finset. [PFCore.lean](PFCore.lean) uses this bijection and the empty and row equations to construct `Majorana1655.LaplaceInput`. Its `ordered_eval` and `ordered_saturation` accept all fixed rows in the specified order. [Polynomial.lean](Polynomial.lean) evaluates the differences and proves the polynomial formula and the first coefficient.
* [Coordinate.lean](Coordinate.lean) proves the three anticommutators and identifies the two coordinate actions with the original insertion matrix and its transpose. [Flow.lean](Flow.lean) gives $[a_i,Q]=u(M_{i\bullet})$, where $a_i$ contracts. [Exponential.lean](Exponential.lean) proves degree $2k$ for the $k$th iterate. The boundary term in the finite exponential therefore vanishes. Hence $a_i p=u(M_{i\bullet})p$, yielding the skew row law without assuming it. [Unique.lean](Unique.lean) gives uniqueness on the entire powerset by induction on cardinality and cancellation of a squared sign. [Source.lean](Source.lean) handles the conversions and the adjacent-row identities.
* [Action.lean](Action.lean) proves that the finite matrix powers and ordered sums of creation matrices compute these columns. [Pinned.lean.in](Pinned.lean.in) and [slice.py](slice.py) elaborate selected declarations read from the local frozen sources only after verifying each whole file. `pinned_put` and `pinned_coupl` discharge the two matrix premises by reduction. `pinned_input` supplies the original sibling's typed input. The template runs separately from the full imports, with no declaration substitutes. It uses the matrix columns directly and omits Euclidean-space wrappers.
* [Direct.lean](Direct.lean) is the original-project client. Its first import is `YM.CF.Fock.Laplace`. It compiles against the original frozen YM build, including `original_raw` on every matrix and `original_column` on skew matrices. Use `replay.py --direct` to require actual imported `paired_vac`, `pf_spread`, `pairWave`, `create`, `Safe` and `polarity`. A successful selected-declaration replay alone does not demonstrate this import.

## Which matrices occur

Use the frozen SU(2) adjoint, realized as one symmetric square. The color form in port coordinates is $P=\left(\begin{smallmatrix}0&0&1\\0&-1&0\\1&0&0\end{smallmatrix}\right)$. In site, spin, color order take
$$
 K=1_{\rm site}\otimes\mathrm{spinJ}\otimes P,\quad
 \Gamma=1_{\rm site}\otimes\mathrm{grading}\otimes 1_3,\quad
 C=-K\Gamma,\quad S=\mathrm{sign}(H_W),\quad D=(1+\Gamma S)/2.
$$
With $A=CD$ the pencil is $C(m1+(1-m)D)$. [Charge.lean](Charge.lean) proves $CD=(C-KS)/2$ when $\Gamma^2=1$. The transpose hypotheses $\Gamma^T K=K\Gamma$, $S^T K=KS$ then imply skewness, since $K^T=-K$. Entrywise conjugation plus self-adjointness and the projector intertwiner suffice for $S$. The matrix proof does not invoke the inverse of $D$.

[Flat.lean](Flat.lean) maps slot $i$ to site $\lfloor i/12\rfloor$, spin $\lfloor (i\bmod 12)/3\rfloor$, and color $i\bmod 3$. It suppresses the singleton multiplicity of the port. The pinned declarations supply the spin, grading and color entries. `Slice.pairing_match` checks that $C$ agrees on every slot with `blockCharge true v` for $v$ sites. [Orientation.lean](Orientation.lean) and [FullSlots.lean](FullSlots.lean) prove the ordered charge sign by sparse row expansion. Each spin pair with entry $tP$ contributes $-t^3$ for either color convention. The spin pairs have opposite signs, so the sign is $(-1)^v$. `Slice.pinned_top` proves the mass-one top coefficient is $+1$ for every equal even side $N=2n$, $v=N^4$, and any $S$. `Slice.pinned_ordered` specializes the displayed polynomial to all slots and fixed rows given $S^T K=KS$ and $12v=2d+b$.

Use the sibling's basis convention $B_c$ with columns the symmetric-square coordinates of $(-i\sigma_j/\sqrt 2)J_2$ and $J_{12}=1=-J_{21}$. Then $B_c^\dagger B_c=B_c^T P B_c=1$ and $\det B_c=-1$. Repeating it $4v$ times gives a full $T$ of determinant $+1$. Pull each row to the port as $rT^\dagger$. [exact.py](exact.py) tests both overall signs of the single color change, including the sibling convention. Its reported determinant for the opposite single-block choice is $+1$. The proof of the full orientation is independent of choosing that sign.

## Source-side obligations and limits

Use [regulator](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md), [measure](../../overlap_adjoint_20261205/measure_and_chiral.md), [weight](../../overlap_adjoint_20261205/gauge_weight.md), [mass](../../overlap_adjoint_20261205/spectral_mass.md), [index](../../overlap_adjoint_20261205/nonabelian_center_index.md) and D11 [anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md), [sources §3](../../overlap_d11_nonexact_center_flux_20261226/sources.md) and [pressure](../../overlap_d11_nonexact_center_flux_20261226/pressure.md) at the main pin.

1. Assemble the physical operator on **fine** fundamental SU(2) links with adjoint transport, equal positive even sides and four independent antiperiodic fermion seams. Use all four negative wrap signs, Wilson mass one, the half-normalized overlap, the corrected fundamental gauge weight including its cutoff and Haar measure. The checked lattice client uses the represented plaquette bound. Its derivation on the corrected fundamental gauge support and its transfer through the Pauli basis still require separate proofs. See [interfaces.md](interfaces.md) for exact source obligations.
2. For ordinary rows include the prescribed $a^{1/2}$ and covector pullback. Equation rows are $FD_m$ with $F=a^{-1/2}V_e$. D11 also multiplies by $\exp(-\xi^T F D_m C^{-1}F^T\xi/2)$. The result above works pointwise with any supplied rows. Coefficient extraction along a varying row or gauge path must include its dependence and the correction. No contact cancellation or integrated equation hierarchy is proved here.
3. Keep magnetic flux and flat center holonomy separate. Link signs can shift a two-form background by a coboundary. They cannot compare inequivalent flux periods. The adjoint is blind to link signs, while the fundamental gauge law and winding probes need their actual transport factors. Keep the fermion spin structure fixed throughout.
4. For the six binary periods use $h=b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}\pmod2$. The D11 zero-mass vacuum vanishes at the 28 odd labels. A leading-coefficient normalized comparison requires a separate nonzero denominator $[m]Z$ after integration. Even labels also require their own nonvanishing vacuum for any ratio. No new index, positivity, comparison between twisted sectors, convergence, uniform pressure, toron estimate, thermodynamic or continuum result is claimed.
