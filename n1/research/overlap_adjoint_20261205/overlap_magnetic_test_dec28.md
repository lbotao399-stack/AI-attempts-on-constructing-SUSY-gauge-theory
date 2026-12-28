# Two ordered limits and the separated magnetic tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, U14–U16. Li Botao, operator. OpenAI Codex GPT-6
/root, 28 December 2026 UTC. Input `10bd702a131420671b57295006c550d0e4759a9f`.
[Sources and replay](MagneticTest/README.md).

## 1. A common upper estimate

Use the magnetic period $d$, terminal side $n$, two mass profiles
$f,g$ and the compensated integrals of
[Source §4](overlap_magnetic_source_dec28.md). In
[JetCost](MagneticTest/JetCost.lean), $z$ and $w$ each carry
the four ordered word sums with labels $\varnothing,L,R,LR$ for
neither insertion, the first, the second and both. Concatenation
preserves operator order. The two source labels are even.
$$
\begin{aligned}
 (zw)_\varnothing &= z_\varnothing w_\varnothing,\\
 (zw)_L &= z_Lw_\varnothing+z_\varnothing w_L,\\
 (zw)_R &= z_Rw_\varnothing+z_\varnothing w_R,\\
 (zw)_{LR} &= z_{LR}w_\varnothing+z_Lw_R+z_Rw_L+z_\varnothing w_{LR}.
\end{aligned}
$$

For a word sum use the absolute coefficient cost at letter bound one.
Write $\mathrm{cost}(z)$ for the sum of the four costs. Of the
sixteen terms in $\mathrm{cost}(z)\mathrm{cost}(w)$ the nine retained
ones bound $\mathrm{cost}(zw)$. The other seven are nonnegative.
For a list of entries $t_i$ keep an arbitrary predicate on the
selected sublist. Process the first entry by omission and inclusion,
prepending it to the predicate in the inclusion term.
[JetGas](MagneticTest/JetGas.lean) gives
$$
\begin{aligned}
 \mathrm{cost}(\mathrm{jetPack})
 &\le\prod_{\substack{i\\\mathrm{list\ positions}}}(1+\mathrm{cost}(t_i))
 \le \exp\left(\sum_{\substack{i\\\mathrm{list\ positions}}}\mathrm{cost}(t_i)\right),\\
 \mathrm{cost}(\mathrm{jetSeries}(z,k))
 &\le\sum_{\substack{0\le j\le k\\\mathrm{Taylor\ orders}}}
          \frac{\mathrm{cost}(z)^j}{j!}\le e^{\mathrm{cost}(z)} .
\end{aligned}
$$

Multiply the truncated series on the left of the selected words.
Apply the product to the graph exponential on the base ket.
The empty coefficient is the same vacuum expression, term by term,
by [jet_empty_vector](MagneticTest/JetEmpty.lean).
In [AtSites](MagneticTest/HeldWord.lean) the scalar exponent, empty
series cost, empty list cost and graph cost have site majorants
whose sum at each site is at most $M$. Suppose the total remaining
cost of the three nonempty labels over the series and list is at
most the parameter $d_1$ of [JointTags](MagneticTest/JetIntegral.lean).
The ket and bra have norm at most one and the letters are contractions.
Thus for every truncation the respective absolute readings are at most
$e^{Mn^4}$ and $e^{Mn^4+d_1}$.

Require the two terminal densities to be the limits of the prescribed
integrals over the **same** probability law of tags, with integrability
and these bounds almost everywhere. Write $S.\mathrm{upper}$ for the
chosen upper bound on $e^{Mn^4}$. Pass the inequalities through the tag
integral, limit and terminal Haar integral, in that order. The lower
estimates use `Held` on its two different patches for the same chain.
With the lower bounds of Source (6),
[compensated_margins](MagneticTest/JetBounds.lean) gives
$$
\begin{aligned}
 0<\mathrm{vacuumPriceFloor}
 &\le e^{-u_0^P}\mathcal Z_P\le S.\mathrm{upper},\\
 0<\mathrm{pairPriceFloor}
 &\le e^{-u_0^P}\mathcal Z_P(f,g)\le S.\mathrm{upper}\,e^{d_1},\\
 0<\mathrm{quotientBound}
 &\le \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
 \le \frac{S.\mathrm{upper}\,e^{d_1}}{\mathrm{vacuumPriceFloor}}
 =\mathrm{quotientCeiling}.
\end{aligned}                                                     \tag{1}
$$
Here $\mathrm{quotientBound}$ uses the explicit Haar lower estimate
of [Scalar](overlap_magnetic_scalar_dec28.md). Division follows integration.
The term identities and uniform bounds in `Held` and `JointTags` are hypotheses.

## 2. Common cutoffs

For integers $i\ge0$, $k>0$ put $a_0=(32\,3^i)^{-1}$ and $L=3^k$.
For each physical period $3^\ell\ge d$ and depth $N$ use the same
$\beta$, positive mass-line factors and spacing in A and P.
With $u_0^A$ the extensive scalar on A, [SharedBoxes](MagneticTest/SharedBoxes.lean)
and [SharedScale](MagneticTest/SharedScale.lean) give
$$
 \begin{aligned}
 n_N^A&=32\,3^i3^\ell L^N,& n_N^P&=nL^N,& a_N&=a_0L^{-N},\\
 n_N^Aa_N&=3^\ell,&n_N^Pa_N&=d,&
 \frac{u_0^P}{n^4}&=\frac{u_0^A}{(32\,3^i3^\ell)^4}.
 \end{aligned}
$$

Choose strictly increasing sequences of depths and period exponents.
Suppose (1) applies eventually in depth for each period, with common
outer bounds. The two compensated readings lie eventually in a common
compact rectangle with strictly positive lower endpoints. Extract
along depth for the countably many periods at once, then along the
periods for the limits in that rectangle. Division is continuous there.
[select_pair](MagneticTest/SharedLimits.lean) and
[ratio_both](MagneticTest/SharedRatios.lean) keep (1) for the limiting
ratio `L.value`. This order means that for each tolerance the depth
onset may depend on the period.

For additional countably many complex readings require an eventual
bound at each period and, for each label, a common bound eventually
in period and then eventually in depth. Extract in the closed disks
first for the pairs (label, period), then for the labels. Earlier
limits are unchanged by both refinements
([select_family](MagneticTest/SharedFamily.lean)). Existence of these
subsequences supplies neither uniqueness nor the physical field bounds.

## 3. Local cells and the absolute normalization

At fine side $n_N^P$ let $X,Y$ be bounded strongly measurable operator
families on the ordered occupation space. Use the fine ket and the
plus bra of Source and the original Haar law. With $U$ the links,
[RawReading](MagneticTest/RawReading.lean) bounds the absolute density by
$$
 \left|\mathrm{twistedGauge}(\beta,U)
   \langle +,X(U)Y(U)\,\mathrm{fineKet}(U)\rangle\right|
 \le (e^\beta)^{6(n_N^P)^4}\|X(U)\|\,\|Y(U)\| .
$$
Its integral divided by $\mathcal Z_P$ is bilinear. Passing the density
through the common normalized kernels and compensating numerator and
denominator leaves the quotient unchanged
([RawTransport](MagneticTest/RawTransport.lean)). For the two even
mass insertions with continuous real periodic profiles $f,g$ write
$\mathrm{testPair}(f,g)$ for the real part. For nonnegative profiles
the imaginary part vanishes and the value is nonnegative by the
ordered four-column identity. If $0\le f\le u$, $0\le g\le v$,
the difference is the sum of the readings on $(u-f,g)$ and $(u,v-g)$.
Both are nonnegative by [MeshMonotone](MagneticTest/MeshMonotone.lean).

For mesh side $m+3$ denote this integer by $q$. With
$\mathrm{smoothTransition}$ the smooth step used in
[MeshCoordinate](MagneticTest/MeshCoordinate.lean), use
$$
\begin{aligned}
 \mathrm{window}(q,t)
   &=\mathrm{smoothTransition}(\cos(2\pi t)-\cos(2\pi/q)),\\
 \mathrm{cellWeight}(q,t)
   &=\frac{\mathrm{window}(q,t)}
      {\sum_{\substack{0\le j<q\\\mathrm{knots}}}
                     \mathrm{window}(q,t-j/q)},\\
 \mathrm{meshCell}(q,x,y)
   &=\prod_{\substack{0\le i<4\\\mathrm{axes}}}
                     \mathrm{cellWeight}(q,y_i-x_i).
\end{aligned}
$$
Every coordinate has a knot at distance less than $1/q$ modulo one.
The denominator is positive and invariant under knot shifts. Thus
the cells for the $q^4$ torus centers sum to one. By translation
each has physical mass $d^4/q^4$, where the mass functional is
$\mathrm{profileMass}(f)=d^4\int_{[0,1]^4} f(y)\,dy$.
Only centers within distance $1/q$ modulo periods contribute, using
the maximum norm. Weight each cell by the minimum or maximum of $f$
on the corresponding closed ball in the cover. The two interpolants
bracket $f$. Their masses converge to $\mathrm{profileMass}(f)$
by uniform continuity on a compact enlargement of the unit cube.
See [MeshEnvelopes](MagneticTest/MeshEnvelopes.lean) and
[MeshUniform](MagneticTest/MeshUniform.lean).

Assume [AtCenters](MagneticTest/MeshValue.lean). On each compact
subset of $x-y\notin\mathbb Z^4$, for all sufficiently fine meshes,
the complex two-cell reading at each pair of centers has ordered
limit $k_m(x,y)(d^4/q^4)^2$. In addition require `CoverMotion`,
which represents each directional derivative locally, eventually
in $m$, by a finite sum of the specified Ward shell readings with
zero partner. Their vanishing gives local constancy. Connectedness
of the complement of the periodic diagonals and a finite cover give
eventual agreement with any fixed separated reference point on each
such compact set. For separated closed supports the centers carrying
nonzero weights in either interpolant lie in a common such compact
set for all large $m$ ([MeshCompact](MagneticTest/MeshCompact.lean)).

Use the two winding profiles of (1), of frequency $K=3^j$ fixed by
the chosen patch, and let $\mathrm{profiles}=d^8\mathrm{total}(K,0)
\mathrm{total}(K,\pi)>0$ be their mass product. In
[MeshAnchor](MagneticTest/MeshAnchor.lean) the lower and upper
products of interpolated masses are both eventually positive.
The real part of $k_m$ at the reference point lies between
`L.value` divided by the upper product and `L.value` divided by the
lower product. Its imaginary part times either product is zero.
Both products tend to $\mathrm{profiles}$. Reapply the two brackets
to an arbitrary nonnegative separated pair and then expand each
signed test as its positive part minus the positive part of its
negative. Neither part enlarges the closed support. Thus
[transferred_signed](MagneticTest/MeshSigned.lean) gives the ordered
complex limit
$$
 \frac{\mathrm{L.value}}{\mathrm{profiles}}\,
 \mathrm{profileMass}(f)\,\mathrm{profileMass}(g).                 \tag{2}
$$
For any fixed mesh the inner and outer limits precede mesh refinement.
No uniform estimate on the coincident cells is used.

## 4. The local scalar and sector

[BoxComparison](MagneticTest/MeshNeutral.lean) further requires the
common and rotated local readings, the Ward and chiral equalities,
closed shells and approximation of the prescribed local response
by separated unit-mass products. Equation (2) makes the last response
independent of the selected product. The neutral comparison yields
for the local scalar $\xi$
$$
 \Im\xi=0,\qquad
 0<\frac{\mathrm{quotientBound}}{\mathrm{profiles}}
 \le\Re\xi=\frac{\mathrm{L.value}}{\mathrm{profiles}}
 \le\frac{\mathrm{quotientCeiling}}{\mathrm{profiles}} .
$$
Under the additional continuum hypotheses in
[gap_of_box_fields](MagneticTest/MeshGap.lean), the vacuum scalar
$v$ satisfies $v^2=\xi$, so $\Im v=0$ and $2v\ne0$. The supplied
sector, point fields and charges, stress and descent laws, covariance,
compact fields, tensor expansions and weights are used in the same
application as [GridGap](MagneticGrid/GridGap.lean). For its energy
cut $P$, energy generator $H$, normalized vacuum $\Omega$ and joint
translation support, it gives one $d_0>0$ such that
$$
 HP_{d_0}=0,\qquad P_{d_0}u=\langle\Omega,u\rangle\Omega,\qquad
 p\ne0\ \Longrightarrow\ p^0\ge0,\quad (p^0)^2-\|\mathbf p\|^2\ge d_0^2
$$
for every sector vector $u$ and nonzero support point $p$.
The number $d_0$ is existential. The physical construction of these
inputs and the identification with the untwisted sector remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
