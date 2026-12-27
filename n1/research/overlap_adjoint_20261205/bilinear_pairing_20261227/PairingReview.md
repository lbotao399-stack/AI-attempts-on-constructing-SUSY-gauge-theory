# Analytic review of the separated bilinear pairing

**Reviewed work** — *A nonzero separated bilinear pairing kills the first spin-two class*

**SHA-256** — `6ad527db5c8644d47c142a21c01cd1a32057b7f280d9c2c5c667a992731aab5b`

**Reviewer** — GPT-6.3 Astra AI review, operated by Shaoyang Guo

**Verdict — conditional pass.** I found no counterexample under the stated common-selection hypotheses. The analytic argument gives $\xi_*[A]=0$ in the algebraic union. For the prescribed normalization, $\xi_*=\xi>0$ on that selection, so the class dies. There is one local citation correction in the proof of the small-gap estimate, given below.

I took the finite propositions of *Finite comparison, two multiplicity lines and a double-image criterion* (SHA-256 `db8e507a88835b17ab67d3d475b15e4b60b7ffe47e6d43296a2bddef12359839`) and the cited construction theorems with their November hypotheses as inputs. These include *The nonzero separated coefficient and the invariant-mass implication*. I did not establish the finite ranks or the auxiliary-torus estimates independently. Source references below use the [overlap texts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fd51be19139e4eccc88401304d7f292a406dc87c/n1/research/overlap_adjoint_20261205) and [mass-gap texts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fd51be19139e4eccc88401304d7f292a406dc87c/n1/research/mass_gap_20261227) at commit `fd51be19139e4eccc88401304d7f292a406dc87c`.

## Which expectation enters the argument?

The depth sequence is fixed before the coupling is chosen. Vacuum energy 658–672 and Symmetry 446–466 first give periods with almost-everywhere energy convergence. After removing the exceptional sets, one takes the coupling-dependent bounded-deficit subsequence. The cutoff limit at each retained period precedes the period limit. Further selections preserve the converged data. This order matters because the exceptional set can depend on the depth sequence.

The scale choices in Twisted pair 14–39 and the additional requirements in Periodic functional 15–57 and Expansion 120–129 must be incorporated in the common construction. Common (1) matches the two integrations at the microscopic end. The auxiliary torus has one fixed side and uses the parameters of each corresponding antiperiodic box. The insertions there use the antiperiodic columns and centering. Periodic functional 306–316 and 414–432 identify the transferred bilinear. Nonvanishing 13–31 and 235–247 gives the number in the selected four-space expectation. The spin-two insertion never needs a Ward identity on the auxiliary torus. Neither sector disintegration nor a change to a pure state occurs in the pairing proof. This reasoning gives no identification with an unrelated zero-energy limit.

Let $f,g$ be separated real unit-mass profiles and $\vartheta$ the fourth-axis reflection. In the older expectation, Trace (5) gives
$$
 \omega_1(\mathsf M_-(f)\mathsf M_-(g))
 =\omega_1(\mathsf M_+(f\circ\vartheta)\mathsf M_+(g\circ\vartheta)).
$$
This map is linear. Witness 98–115 and 417–432 ensure that the running matrix commutes with the exchange, and both charged means vanish. Older fields (10) transports each side on the same sequences. Expansion Proposition 3 gives the point interpretation. Thus the normalization in Algebra 275–281 yields $\xi_*=\xi$. A useful sign test is to replace $\bar\varphi$ by $i\bar\varphi$. The number changes to $-\xi$. The reflected Hilbert norm, which uses an antilinear map and the reversal rules of Reflection (13)–(14), cannot by itself fix this phase.

## Variation with one fixed charge

Put $q=Q_-$ and use $\mathfrak c$ for the positive coefficient in the mixed bracket. Write $r_J$ for the nonzero undotted current coefficient of Algebra, Theorem 3. There is a direct check of all four derivatives of $S_*=\bar\varphi$ from Algebra (14), (33). Set
$$
 B_{-\dot\beta}=\mathfrak c^{-1}\bar\Lambda_{\dot\beta},
 \qquad
 B_{+\dot\beta}=\frac{3}{2r_J\mathfrak c\,\epsilon_{-+}}J_{+\dot\beta+}.
$$
Then $qB_{\alpha\dot\beta}=\partial_{\alpha\dot\beta}S_*$. The term with $\epsilon_{++}$ vanishes. The Pauli matrix conversion $t^\nu_{\alpha\dot\beta}$ is invertible by Algebra (3), whose pairing is complex bilinear. Applying its inverse gives Cartesian primitives of top at most $7/2$. No conjugation of the coefficients is required.

At fixed width $t$, differentiation of a translated test gives $-\partial_{y_\mu}f_{t,x}(y)$, which inserts $+\partial_\mu S_*$ by the field convention of Symmetry (2). For the ordered product $G$ of the primitive and the other two closed even fields, Symmetry (3) gives
$$
 0=\omega((qG)W)-\omega(G\,qW).
$$
There is no exchange sign from the two spectators. For the even local coefficient $D$ the sign between these two terms is plus. The path keeps all supports disjoint. No coincident product, Pauli cancellation at a shared point, or derivative of an expansion coefficient enters.

## Uniformity as the gap shrinks

This is the step most sensitive to the order of quantifiers. Expansion 131–139 excludes the ratio $\sigma=R^{63}$ for small $R$. A fixed-gap remainder of the form $R^m e^{1/\sigma}$ with $m>0$ illustrates the logical problem. It obeys a bound at each fixed gap and would destroy the motion estimate. I checked the extra argument for (5) against the evaluated-array bounds.

1. Strip the ordinary physical factors as in Expansion 423–431. At level $s\ge j$, write $M=M_{j,s}$ and $X=\Xi_j/\sigma$. A single shape costs $\sigma^{-4}$ and finitely many further inverse powers for its derivatives. Columns 123–140 and Products 131–156 allow this count to be made for that input. The proof in Short 233–238 bounds the array by $X^C M^C$, with a polynomial root count. Using the distribution seminorm for the entire word with a detector of increasing top would lose the required independence.
2. At each positive gap the diagonal lifts vanish by Products 639–655. Insert the actual cover lower bound $c\sigma M^{19/20}/b_j$ into the recursion in Short 240–259. Above the threshold $H$ in the reviewed proof, the ratio of this bound to $M^{9/10}$ grows as $\sigma M^{1/20}/b_j$. Choosing the threshold exponent sufficiently large absorbs the logarithms of every fixed polynomial cost and leaves a summable exponential, also after summing roots. The first crossing has $M\le X^C$ by Short (1)–(2). Below it, each linear chain costs at most the square of its scale ratio. A tree on $k$ inputs has at most $k-1$ branch vertices, at most $k$ lines at a level, and polynomially many choices in $1+\log X$ of the branch levels. Hence the cost stays polynomial in $X$ even across plateaus. The same estimate applies if the cutoff comes first.
3. **Citation correction at line 72.** Short, Lemma 1(c) explicitly leaves out the subtracted singleton scalars. For a singleton the compensating number is bounded by summing the linear scalar estimate of Columns (2) against the total array norm at the next level. There is no child multiplicity in that norm. Its polynomial bound at $j$ and the decay below $j$ from Short 254–259 suffice. Expansion 159–162 gives precisely this step. Thus the needed bound follows with the same dependence.
4. Multiplication of each input by $\sigma^B$ now absorbs all inner losses for a single finite $B$. The extra cover at the merge costs a one-step polynomial. Expansion 229–275 uses the arrays at $j$ and the inner scalars, followed by a linear flow. In 325–332 the weight $M^{-C_1|I|}$ supplies one-group decay. The fixed gap between distinct groups gives the exponential in Generation (20). The location of the inner exponential tail no longer enters. The operation on the auxiliary nilpotents is linear and is used with coefficient extraction. Singleton means can be bounded before centering by the empty subtraction order in Expansion (16) and the scalar estimate above. Center over subsets and undo the scaling once. Expansion (20), (23) and 548–553 then yield (5) with loss $\sigma^{-kB}$. Only the constants and onset at this stage need depend on the output order and exterior.

## The detector and motion

Under survival, $A$ is outside $qU\cap U_{\le\Lambda}$ for every sufficiently large finite $\Lambda$. The decomposition by $(n,c,j_R)$ respects the shift of $q$. A functional taking value one on $A$ and vanishing on this intersection can therefore be chosen in the indicated block. No projection of a primitive to a prescribed undotted spin is necessary.

The restriction to one even field per exterior row is justified. In the even free quotient, Field equations 82–102 separates vectors by two-point tests. Vanishing on an open cone would extend to the connected punctured space by real analyticity of the free kernels. Choose a finite nonsingular minor with compact supports in the cone. After scaling the profiles in the derivative units of Short (3), the centered matrix in pulled-back coordinates converges to this minor by Short (9) and Symmetry 532–551. Fix one sufficiently small comparison scale. The physical change of coordinates is invertible at that scale. Its conditioning can depend on $\Lambda$. The odd part vanishes against the even rows.

Consequently the **sum** with $qW_\nu$ annihilates every local term through $\Lambda-1/2$ at the original base, by the odd Ward rule or parity. It also kills numbers. Individual rows need not vanish. The coefficient must be the same for every row and every translated base. For fixed relative positions, one may take any limit of the regulator coefficients in Expansion 304–306 and 433–435. These selections leave the functional unchanged. The bound applies to the actual smooth correlation before integration along the path.

With $B$ already fixed, take $l=189B+41/2$, $b=1501/2$ and $\Lambda\ge\max(l,b)+1$, then choose the detector. Keep it fixed while $R$ decreases through interior spacings. The centers of $A$ and one $S_*$ are fixed relative to the common base at $0$ and $Re_1$. The other $S_*$ moves from $5tv$ to $Re_1+5tv$. The arcs and segment stay at least $5t$ from both fixed centers, leaving support gaps of at least $3t$. Replacing just the moving factor by its primitive gives total top $7+3+7/2=27/2$. There is no residual width derivative. For this product the exponent is
$$
 l+1-27/2-1/4-3\cdot63B=31/4.
$$
The path length is $O(R)$ uniformly in direction. At the common width $t=R^{64}$ the endpoint difference is therefore $O(R^{35/4})$.

## Endpoint test

For the first pair let $C_t$ map the full spin-two multiplet to the coefficient space. The rotated coefficient on the fixed input is $D(g)C_t(D(g)^{-1}A)$. The same finite average can realize the Haar projections on both map spaces and the vacuum functionals. The first number vanishes by spin. The second is exactly $\xi_*$ by separation and unit masses. Both pairs are neutral. Although $q$ need not commute with $D(g)$, the entire input multiplet is jointly closed. Testing the rotated configurations at fixed $q$ yields $|qD_t|=O(t^{3/4})$ by a finite separating family. A bounded inverse on a complement of the kernel corrects this to a cycle inside the required sector.

For the scalar case Symmetry 610–619 intertwines the spin actions under antilinear reflection. The reflected flux exchanges the current families up to a spin-frame choice and nonzero normalization, by Symmetry 555–559 and 569–576. Neutral charge is preserved. This transports Ring, Theorem 1(b). Together with the assumed top-ten image for the other pair, one obtains $qY_t$ with $w(Y_t)\le u-1/2$ and $|Y_t|\le Ct^{-11}$ for $u=6,10$.

A fixed-exterior error estimate alone would fail here. For both slanted planes in the reviewed proof the singleton has distance $h=R/(2\sqrt2)$ from the plane, up to $O(t)$. Each detector row can be chosen with $y_4-z_4>|y_1-z_1|$ by a fixed positive margin. The exterior and its reflection therefore remain separated from each other and from the approaching pair. In the squared norm of the opposite word, expand the singleton and its reflection at scale $R$. Their scaled separation stays bounded below. Expansion (30) and Cauchy–Schwarz bound the vacuum pair by $O(R^{-2w-1/2})$, and (2) gives the same coarse bound for the other terms. For $w\le7$ this allows $O(R^{-9})$ for the norm. Point profiles may be integrated at each fixed $R$ by Proposition 3.

Orient the normal so the inner cluster is in the positive half. Since $t^{3/4}\le h$, Expansion (4) applies. The exponent for its error against the other side is $48-(u+1)-9\ge28$. The coefficient changes from uniqueness and correction to a cycle have exponent $48-u-1/4-9\ge115/4$. These bounds allow the average before moving the variation to the detector. Expand the resulting odd pair at the **original** base, including when $Y_t$ is displaced. Sum the rows at each fixed point offset before integrating that offset. All local terms through $b$ cancel and the remaining exponent is
$$
 b+1-33/2-1/4-64\cdot11=123/4.
$$
Thus the possibly large primitive is paid for before the limit. The surviving second number multiplies the smeared singleton tending to $\ell(A)=1$. The two limits are $0$ and $\xi_*$. Equality under survival proves the implication.

## Consequences and limits of the review

With the two graded lines and the finite image criterion assumed, leading-term descent terminates on every element of the algebraic union. A primitive with top above $25/2$ can be lowered. One strictly below would descend to $13/2$, contradicting the bounded class at seven. For two corrected lifts of the same graded source class, subtract an actual boundary lifting their leading difference. The remaining lower input maps through top seven and descends to $13/2$ without changing its image. This proves independence of the arrow from the lifts. The primitive of $A$ now shows that the graded source maps nontrivially to the target line. The same descent excludes a closed lift of that source and gives the two ordinary vanishings. At target bound 13 the double-image criterion gives a primitive through 12. Any smaller one would lower the first single primitive as well. The scalar of the connecting map depends on the generators. The argument fixes neither its phase nor its value in terms of $\xi$.
