# Temporal decay of the original two-gluino cofactor through Pfaffian zeros

Issue 149, Wilson–Majorana B08.3, input `9e184a9`. Li Botao, human operator. OpenAI Codex, calculation. Let $u=4803/10000$ from the [four-direction angular forest](../reviews/conditional_angular_forest.md). The time separation is $t=N/3$, $\beta/\log N$ tends to a finite positive limit, and all fine fermions and outgoing October gauge transitions are integrated. For each of the six original vacuum-divided Ward rows, or any projected electric/magnetic pair, let $R$ be the integral of its *absolute undivided* fixed-field coefficient divided by the actual signed partition $Z_m$. For any fixed $0\le b<u$, any sequence $-b/\beta\le m\le1/2592$ with $m\to m_*$ satisfies
$$
 \limsup_{N\to\infty}\frac{\beta}{N}\log\left[(1+m)^t R\right]
 \le -\frac{u}{3(1+m_*)}.                                             \tag{1}
$$
At the prescribed negative running endpoint $m=-12/(25\beta)$ this gives $\limsup(\beta/N)\log R\le-1/10000$. At $m=0$ it gives $-1601/10000$. For each fitted product divided by $Z_m^2$ the bounds on its absolute magnitude have twice these exponents. At fixed positive $m$ equation (1) improves the physical *open-row* coefficient in the [one-sheet estimate](positive_endpoint_slice_shift.md). Equation (1) does not use a fieldwise inverse of the original operator.

## Positive comparison on the fine lattice

Use the original four-dimensional Neumann rectangles of volume between fixed multiples of $\beta^2$, at $d=u/\beta$. Let $P$ be the diagonal site projection onto the union of defective boxes, $v$ its number of sites, $D=D_W(m)$, and $A=D+dP$ the auxiliary Wilson matrix. The strict rate margin of the [rational forest check](../reviews/check_conditional_angular_forest.py) also holds at this $u$: the checked trial value is $u+10^{-6}$. A good box has covariant Neumann half-Laplacian at least $d$. At every field the Hermitian part obeys
$$
 \operatorname{Re}A\ge\theta W+[m+(1-\theta)d]I ,
$$
where $W$ is the covariant spacetime Wilson half-Laplacian and $0<\theta<1-b/u$. Use the physical orientation on $C A$ where $C$ is the unitary charge matrix. On the positive auxiliary measure the probability of simultaneous specified defects is at most $\exp(-c\sum_B v_B)$ where the sum is over their box volumes. Also $Z_m/Z_{\rm aux}\ge1-o(1)$. These are the conditional forcing and mass-removal estimates of the [forest proof, (2)](../reviews/conditional_angular_forest.md). They extend to the stated positive masses with the same constants: the Hermitian lower bound, one-site inverse bound, and positive interpolation during forced box deletion all improve upon increasing $m$. The one-link Wilson staple and its maximal strength $6\beta$ are unchanged. Consequently for each fixed $K>0$,
$$
 \mathbb E_{\rm aux} e^{Kdv}
 \le \exp\!\left[\sum_{B\;{\rm Neumann\ boxes}}
       e^{-c v_B}(e^{Kd v_B}-1)\right]=1+o(1).                         \tag{2}
$$
Indeed $Kd<c/2$ eventually, while there are at most $N^4$ boxes. All estimates also hold after prescribing the temporal links and the spatial links at finitely many clover sheets as allowed in that proof, using the fixed-temporal four-direction forest.

Choose $\eta>0$ with $(1-\theta)u-\eta>b$, and choose the temporal tilt
$$
 e^\alpha=1+m+[(1-\theta)u-\eta]/\beta.
$$
Use $f$ equal to periodic temporal distance from the gluino source sheet (clipped at the sink distance if needed). Conjugating $A$ by $e^{\alpha f}$ perturbs only the temporal Wilson shift, by norm at most $e^\alpha-1$ since its two transport directions act on orthogonal spin projectors. The tilted operator has Hermitian part at least $H=\theta W+(\eta/\beta)I$. Its inverse between the $H^{1/2}$ factors has norm at most one. A single spin-color site row has squared $H^{-1/2}$ cost at most $C_{\theta,\eta}$, by the [diagonal heat bound][heat]. Explicitly its diagonal resolvent is bounded by the periodic scalar one by the covariant heat-kernel walk expansion, and the latter stays bounded in four dimensions, with zero-mode contribution $\beta/(\eta N^4)$. General unit source or sink rows cost at most $\sqrt{\beta/\eta}$ each.

## A scalar minimum-modulus estimate

Suppose a polynomial $F$ has $F(0)=1$ and $\max_{|z|\le8}|F(z)|\le e^a$, $a\ge0$. There exists a circle of radius $s$ with $1<s<2$ on which $|F|\ge e^{-Ca}$, with an absolute $C$. Choose $4<T<6$ with no zero on the radius-$T$ circle. By Jensen's formula there are at most $a/\log(8/6)$ zeros in it, counted with multiplicities (apply Jensen at radii increasing to eight). Divide out their Blaschke factors $T(z-z_j)/(T^2-\overline z_j z)$, leaving a zero-free function $h$ of boundary modulus $|F|$ and $|h(0)|\ge1$. Harnack's inequality on $a-\log|h|\ge0$ gives $\log|h|\ge-2a$ for $|z|\le2$. Each factor at radius $s$ has modulus at least $|s-|z_j||/8$. The integral from one to two of $\log^+(1/|s-|z_j||)$ is at most two. Some $s$ has the sum of these terms at most twice the number of zeros, which proves the claim. For $a=0$ the polynomial is constant by the maximum modulus principle.

## Removing the mass corrections in a bordered determinant

At each fixed field set $A_z=A-zdP$. Let
$$
 F(z)=\operatorname{Pf}(CA_z)/\operatorname{Pf}(CA),\qquad
 p(z)=F(z)\,\ell A_z^{-1} r .
$$
Here $r$ is a source column and $\ell$ a sink row, with the original site-local charge conversion absorbed into either row. Both have norm at most one in this calculation. The definition of $p$ extends polynomially as the undivided two-gluino cofactor, including at singular $A_z$. Write $G=A^{-1}$. The product $F(z)p(z)$ is the coefficient linear in $s$ of
$$
 \det(A_z+s r\ell)/\det A.
$$
This follows from the rank-one determinant identity where $A_z$ is invertible and then by polynomial identity everywhere. Expand in the $12v$ individual spin-color coordinates supporting $P$. For a subset $J$ of those coordinates let $E_J$ restrict a spinor to them. The coefficient equals
$$
 \sum_{J\;{\rm coordinate\ subsets}}(-zd)^{|J|}
 \det\begin{pmatrix}
 \ell G r & \ell G E_J^* \\
 E_JG r & E_J G E_J^*
 \end{pmatrix}.                                                      \tag{3}
$$
Indeed each chosen diagonal update contributes one row and one column to the principal minor in the matrix determinant lemma, along with the distinguished rank-one update.

Replace $G$ in this minor by the inverse of the tilted matrix. On undoing the tilt each internal coordinate appears with opposite row and column weights, which cancel exactly in the determinant. The external source and sink contribute $e^{-\alpha t}$ at gap $t$, including when the two spatial profiles are extended on their respective sheets. Apply the determinant Gram bound to the tilted inverse between the $H^{1/2}$ factors. The minor's magnitude is at most $e^{-\alpha t}(\beta/\eta)C_{\theta,\eta}^{|J|}$. Thus on $|z|\le2$,
$$
 |F(z)p(z)|\le e^{-\alpha t}(\beta/\eta)(1+2 C_{\theta,\eta}d)^{12v}.
$$
For $F(z)^2=\det(A_z)/\det A$ drop the distinguished update. Each remaining minor is bounded by $C_{\theta,\eta}^{|J|}$ from the same Gram calculation. Hence $\log\max_{|z|\le8}|F(z)|\le C'_{\theta,\eta}d v$. The preceding minimum-modulus estimate supplies a circle outside radius one where division by $F$ costs at most $e^{C''_{\theta,\eta}dv}$. The polynomial $p$ has no pole even if that circle surrounds Pfaffian zeros. By the maximum modulus bound,
$$
 |p(1)|\le(\beta/\eta)\exp[-\alpha t+C'''_{\theta,\eta}d v].            \tag{4}
$$
This retains the entire temporal exponent during mass removal. The circle may depend on the field since the final pointwise bound does not.

Integrate (4) using (2), then divide by $Z_m/Z_{\rm aux}$. Bounded clover leaves, the spatially normalized source and sink, the spin sums and the shifts $t\pm1$ change the prefactor by a constant. A fixed spatial point and full sink sum cost at most a further $N^{3/2}$. Under spatial translation symmetry either representation gives the same signed row. For the sum of the absolute terms in the point-source experiment the polynomial factor also disappears from the logarithmic rate. As $N\to\infty$,
$$
 \beta[\alpha-\log(1+m)]\longrightarrow
 \frac{(1-\theta)u-\eta}{1+m_*}.
$$
Take $\theta,\eta$ down to zero after that limit to get (1). This uses a separate fixed choice of constants in (2) at each pair of tolerances. Unit terminal integration of the recovered October history preserves the physical signed coefficient and the bound. For the fitted quotient a lower bound on its own signed denominator and the remaining electric/magnetic ordering are still needed. [Exact bordered-minor and singular-Pfaffian replay](check_signed_temporal_decay.py)

[heat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_spatial_row_heat_review.md

## All even source degrees with an odd group at each end

The same coefficient of $t$ in (4) holds for the complete original $2j$-gluino tensor on two separated time sheets whenever each sheet carries an odd number of rows. The constant multiplying $dv$ in (4) stays independent of $j$. To see this, write $K$ for the skew $2j$-by-$2j$ table of contractions $K_{ik}=\ell_i A_z^{-1}C^{-1}\ell_k^{\mathsf T}$; the transpose is the original Grassmann transpose. Use the exact identity
$$
 \operatorname{Pf}K=2^{-j}(-1)^{j(j-1)/2}
 \sum_{\substack{I\subset\{1,\ldots,2j\},\ |I|=j\\{\rm row\ choices}}}
       \operatorname{sgn}(I,I^c)\det K_{I,I^c}.
$$
The permutation sign lists the increasing orders of $I$ and its complement. Expanding a determinant places the first member of each pair on its row side. Every Pfaffian matching has $2^j$ such choices; reversing a pair changes both the permutation sign and the skew entry sign. Moving the first members to the front costs $(-1)^{j(j-1)/2}$.

For each term multiply by $F(z)^2$. Mark $j$ distinct rank-one updates in the determinant of $A_z$, with rows from $I$ and columns $C^{-1}\ell_k^{\mathsf T}$ from $I^c$, listed in their stated orders. The coefficient of the product of their $j$ scalar variables divided by $\det A$ is $F(z)^2\det K_{I,I^c}$. Expanding the $|J|$ internal updates gives (3) with a $j$-row external border. All internal tilt weights cancel. The number of external rows minus external columns on the sink sheet is odd, since their total there is odd. Use the sign of the temporal tilt that extracts an exponential with this absolute imbalance times $t$, giving at least the factor $e^{-\alpha t}$. Both tilt signs have the same Hermitian floor. Each external row contributes at most $C_{\theta,\eta}\min(\sqrt\beta,s_i^{1/4})$ in the heat estimate, where $s_i$ is its support size in fine sites, by the [mixed-row heat bound][heat]. The unitary charge conversion preserves support and norm. The determinant Gram estimate and $2^{-j}\binom{2j}{j}\le2^j$ therefore give on $|z|\le2$ the bound
$$
 |F(z)^2\operatorname{Pf}K|
 \le e^{-\alpha t}(1+2C_{\theta,\eta}d)^{12v}
      C_{\theta,\eta}^{2j}
      \prod_{i\;{\rm source\ rows}}\min(\sqrt\beta,s_i^{1/4}).
$$
One factor of $F$ belongs to the physical marked polynomial. Divide out the other on the same minimum-modulus circle, then apply the maximum principle and (2). Only the displayed row factors depend on the source order. The proof also covers two families of time sheets at separation $t$ by making the temporal distance weight equal zero on the first family and clipping it at $t$ on the second. Coincident or linearly dependent rows are allowed by the determinant identity.
