# Separate microscopic contacts with designated measured paths

Research note for the adjoint-overlap route, E10.2, 29 December 2026. Conditional on the source estimates listed below. The public snapshot is [efbafbcb](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/efbafbcb5022c49b38caa9f1a00ebfb419678dd5). [Source register](SOURCES.tsv) gives full paths, blobs and SHA-256 digests. References below use its keys. All powers refer to the original normalization. No change of source, score or review status is proposed.

## 1. Results and scope

Consider one **continuing** physical row of WardLimits §1 in the original prescription. This includes each of the two current-channel equations, the six breaking rows separately and their stated linear current comparisons. Keep both one-letter terms of Super (9a). Fix any retained physical list at level $t$ in the scope of WardLimits, with its original products. In Near (4) specify a set $L$ on this row. Count in $L$ the transported equation labels $e$ and transported ordinary labels $u$, including nested grids, the admitted extra grids and rays. Other labels may be present, including local labels. Use the completed deterministic counting budgets, including the birth budget where applicable, throughout.

**Theorem 1.** The individual signed summand of Near (4) at this $L$, after the physical reading, tends to zero in total variation if the counts dominate a row of the following table. This holds also for the corresponding summand in the positive inverse Near (5). At fixed resolutions the bound is $C a^{1/16}$ on the unit balls. It applies before summing over designated sets, and to each fixed direct-hit assignment with the original centered complementary word.

| At least this many designated equation paths | At least this many designated ordinary paths |
|---:|---:|
| 0 | 13 |
| 1 | 9 |
| 2 | 6 |
| 4 | 1 |
| 5 | 0 |

The table gives a sufficient condition when no information about the rest of the list is used. A sharper test applies to a **specified assignment**. Write $k=0,1,2,3$ for the number of direct shifts at the physical row, $j$ for the number of those shifts using ordinary labels, and $e',u'$ for the designated equation and ordinary paths *still unconsumed*. In eighths of a power of $a$, set
$$
       p(k)=4(k+1)+8\max(4-2k,0),
       \qquad (p(0),p(1),p(2),p(3))=(36,24,12,16).
$$
For every $\epsilon>0$ the bound is
$$
   C_\epsilon\,a^{(15e'+3u'+8j-p(k))/8-\epsilon}.                 \tag{1}
$$
The constant includes the original row norms multiplicatively. For instance a double hit on the gauge cubic with *one* remaining designated equation path gains $3/8-\epsilon$. A triple hit of three equations with a further designated equation and ordinary path gains $1/4-\epsilon$. Both statements allow all three consumed rows to concentrate at lattice width one.

**Theorem 2.** For the fully shifted cubic, the exact complement restricted by any nonempty remaining designation, including local labels, has uniform integrated exterior norm $O_\epsilon(a^{3/8-\epsilon})$ at each fixed root. The same bound holds for the error in replacing the **unrestricted** complement by its true scalar part $Z_{\rm c}T$. A single sufficiently broad consumed path therefore improves the leading-term comparison, even if the other two concentrate arbitrarily. A single fixed positive physical width makes the raw triple vanish at rate $O(\beta_N^{-1/2})$ with two arbitrary other transported rows. Section 6 gives precise shrinking and distributed-width variants.

These are cutoff estimates for real terms of the historical expansion. The elementary contact at issue comes from Near (1)–(6). The double shift leaves a centered letter. It is distinct from taking two Grassmann derivatives of an external physical composite. The latter operation does not follow from (1). The proofs leave open low-count concentrated assignments, separate contacts for other higher-weight rows, and arbitrary simultaneous continuing insertions.

## 2. Common source and order of operations

Use the selected massless adjoint SU(2) Majorana half-overlap with periodic gauge links, all four spin axes antiperiodic, fixed smooth collar, zero angle, trivial imposed center, positive exponent, original orientation, all rank and saturation sectors, and the single signed vacuum denominator $\mathcal Z$. Assume the actual estimates in the register and their November inputs, including the common almost-every-coupling and energy selections. Fix a selected period $d$, event level $q$ and sufficiently late retained level $t$. First send the ultraviolet cutoff $N$ to infinity on this trajectory, then take the schedule's later limits. Put $a=a_N$ and $y=x_N$. At fixed $d$, $y$ and the top $\beta_N$ are comparable to $1+|\log a|$. Constants may depend on all fixed orders, resolutions, physical tests, $d$ and $t$. We conclude an iterated zero limit from the bound at each fixed $q,t,d$. Uniformity in deterministic elementary row norms permits changing rows within those balls at this stage. For a common diagonal include each new estimate in the finite list used to choose the cutoff onset at fixed $q,t,d$, as in WardLimits 595–649. No estimate is asserted for arbitrary moving resolutions, growing list length or changing observation graphs.

Write $d\lambda=d\mu/\mathcal Z$ for the original positive integration measure on links and the actual auxiliary draws, with signs in the coefficient, $T$ for the unmarked centered exterior ket and $d|\rho_t|=\|T\|d\lambda$. All inequalities on exterior norms are before the final observed marginal. The argument never divides by a configuration's Pfaffian, $T$ or a source coefficient.

Use Near lines 57–275. After the combined equation correction, with $r=\sqrt a V^T\eta,\ z=B_t^T\zeta$, the factors are
$$
   Z_{\rm sc}=Z_{\rm c}\exp(r^TC^{-1}r/2), \qquad
   Z_{\rm c}=\exp(\xi^TFC^{-1}r+\eta^TN\eta/2),
$$
$$
   \exp\{\theta^TC^{-1}(F^T\xi+r)+\xi^TFC^{-1}z+r^TC^{-1}z\}
               \Phi(\Psi;\theta+r+z).                              \tag{2}
$$
Here $N$ inside the quadratic form denotes the common birth matrix. In particular the centered formula lacks the extra output self-form in the raw variant of Element (1). Every designation forbids a whole scalar pair touching that label. This leaves each designated label as a direct shift, an ordinary centered row, or a multiplication on the output. Every unconsumed designated equation is necessarily in the last class. The other labels keep all permitted scalar terms. Expand these records before estimating and keep the prescribed shuffles and charge components.

At fixed root the bumps and any further bounded deterministic fine-site factors fit Count §1, including at lattice width one. Hold noise entries fixed. For joint test data use the absolutely summable tensor expansion of WardLimits lines 300–347 and Triple §3. All norms below precede the final bounded Borel reading on the common $W_0$. Apply the stated absolute coordinate expansion to fixed-width Borel coefficients, as in Schedule §5. For the comparison inside $\nu_q$ use $\partial^c(G_AF_q\Phi)$, including both shifted arguments of Near (8). For the unchanged continuing singleton in $\mathsf T_{N,q}(P,I)(\partial^c\Phi)$ use $G_A\partial^c\Phi$. Keep any earlier physical changes in the order of WardLimits (3)–(4). The fixed-level derivative bound applies to each prescription separately. No derivative acts on a sampled site profile, path or gauge frame.

For a given unpaired set $A$ at its true sites and bumps $\eta_i$, the inverse term at $D\subseteq A$ has multiplier
$$
   \prod_{i\in D}\eta_i\prod_{i\in A\setminus D}(1-\eta_i).
$$
This follows by applying Near (4) on the remaining entries of the array. It uses the same signed record. Expanding the second product only adds mandatory unpaired labels to $D$. Thus a bound on the forward summands with a monotone count condition also bounds each such inverse term. On a simultaneous plateau for the directly consumed set $J$, an inverse term missing one of $J$ vanishes exactly. A forward term missing that label need not vanish. See [ContactDesignations](../XuGap/ContactDesignations.lean).

## 3. The weighted complement estimate

This section supplies the extra powers in (1). Fix all direct sites and hold the leftover physical letters as a fixed list of bare centered coordinates. Keep their full exterior output. An unpaired transported label in (2) can be one of the following.

* An ordinary centered path contributes its column with factor $\sqrt a$ to the centered ket.
* An equation path multiplying the output contributes the row $a^{-1/2}v^T C^{-1} B_t^T$.
* An ordinary path multiplying the output contributes the row $a^{1/2}v^T C^{-1} B_t^T$.

Let their counts be $m,b,c$, respectively. There can also be $\ell$ centered local ordinary rows and further local output multiplications, and optionally the fixed even clover product $Y$ of Complement §1. Let $T_I$ denote the ket with the centered list including fixed coordinates. Write $E$ for the product of the Euclidean norms of all $b+c$ output path rows. Exterior multiplication costs at most this product in operator norm. Bound local output rows by Element (3) pointwise, at cost $C_\epsilon a^{-\epsilon}$ in total. Every fixed product of elementary scalar entries has a polynomial envelope in $1+y$ by Element §2 and Count §1. These bounds are taken **outside** the following integral, irrespective of their correlations.

We prove
$$
 \int |Y| E\|T_I\|\,d\lambda
 \le C_\epsilon a^{3m/8+15b/8+23c/8+2\ell/5-\epsilon}.            \tag{3}
$$
With no rays among these $m+b+c$ paths the three path credits become $1/2,2,3$. Other scalar pairs and consumed paths can still use rays.

### 3.1. Put the numeric output weights on one side of the square

Resolve fixed chiral components. For $A\subseteq I$, let $P_t(A)$ be the nonnegative complete-line evaluation of Complete (1), with partners in the original signed order. The pointwise identity there followed by taking square roots and Cauchy–Schwarz gives
$$
  \int |Y| E\|T_I\|\,d\lambda \le
  \sum_{A\subseteq I}
     \left(\int |Y|^2 E^2 P_t(A)\,d\lambda\right)^{1/2}
     \left(\int P_t(I\setminus A)\,d\lambda\right)^{1/2}.         \tag{4}
$$
The linear reader for $P_t(A)$ is the invariant complete-line functional $\xi_t$ of norm $2^{3V_t}$ in ComplementReview lines 32–77. The two factors in (4) are on the very same history measure. The finite number of assignments and chiralities only changes the constant. [ContactPairing](../XuGap/ContactPairing.lean) gives the measure-theoretic transfer with explicit hypotheses.

The first integral in (4) is nonnegative. **Expand it as a signed linear reading before taking absolute values.** For each assigned row $e_i$, its numeric square is $\sum_\alpha (e_i)_\alpha\overline{(e_i)_\alpha}$. Thus there are two path occurrences per assigned row, with the output index contracted by its invariant metric. The actual columns $B_t$ are present on both. This is a scalar multiplier of the positive reading. It makes no assertion identifying a product of two odd exterior multiplications with a numeric square. Likewise there are two path occurrences per centered path in $A$, and two local directions per local centered row in $A$. Denote their original counts by $m_A,\ell_A$. Each factor $Y$ occurs together with its conjugate. The second integral has just the centered pairs of $I\setminus A$.

### 3.2. Why the signed endpoint test applies here

The following checks give the extension from the scalar-weight argument of Complement §2 to the additional numeric squares. They are essential because these rows are functions of the history.

1. At fixed widths rotate the fine sites with the induced transformations on the actual draws as in Ordinary §3 and Count §1. At each centered path the terminal action cancels by covariance. At the end of an assigned path it cancels against the corresponding column of $B_t$. The remaining action at the output cancels **in the sum over $\alpha$**, just as in Column §5 for a single row. The complete-line functional is invariant. Conjugation preserves the real color rotations and the original lifts. Each local direction is a singlet. The finitely many prescribed microscopic coordinates can be treated as fixed ends. Every remaining singleton path root outside the fixed ends and clover roots gives zero. Sum root weights at repeated roots by counting Cauchy–Schwarz on two and unit bounds on the others. At exceptional singleton roots use the finite list. This is uniform in fixed positions and costs at most a polynomial in $1+y$ on summing widths. Keep the output metric and all color sums intact during this averaging.
2. On each remaining width and root choice apply the witness test in Endpoint §§1–2 and CPaths §2 to the variable paths and clovers. The only new products are the numeric pairs of assigned columns just described. For a fixed fine input coordinate, the column of $B_t$ uses fine links only in its first-step windows when subsequent fields and choices are fixed, by Retained §5 and Column lines 432–452. For a long path without a witness, exclude these windows for **every occurrence** in the interval replacement, including the path under test. Also exclude the fixed coordinates, local stencils and clover windows. There are boundedly many windows at any given tuple of sites. Apply Passage (1) with the shorter stretch of Short §2 to the microscopic centered word. The numeric column entries now belong to the complementary data allowed in Passage lines 39–98. The ket keeps its full dependence on the selected bonds. This justifies the same comparison even though the numeric entries are outside the exterior algebra. The sums over output indices are fixed at $t$. A short path without a witness vanishes by the singleton rotation. For a long one the simultaneous replacement of all uses of each through interval, followed by Haar averaging the remaining adjoint, gives $O_P(a^P)$ for any prescribed $P$. This uses the original marginal at each step of Endpoint lines 162–230. Taking a larger initial power covers the polynomial site counts. Local positions need expansion only in this error. Neither local singlets nor the first-step column windows need to enter the main witness list.
3. After imposing the remaining position restrictions, use the pointwise column bound of Retained (7), $\sup_v\|(B_t)_{\cdot v}\|_1\le C_\delta a^{5/2-\delta}$, once per assigned occurrence. The centered coordinates at the specified sites cost $C_\epsilon a^{-\epsilon}$ by Retained (1), dropping the distance gains. If $\ell_A>0$, keep the local sums intact and apply LocalRead (1) at these fixed coordinates to gain $a^{4\ell_A/5-\epsilon}$ for the $2\ell_A$ local directions. The surviving endpoint restrictions involve no local summation positions. This is precisely the order of operations in CPaths lines 346–380. Use the fixed reader norm only once.

### 3.3. A count retaining the power per path

Set $D_*=\lceil y^6\rceil,\ M_0=\lceil a^{-1/4}\rceil$. Suppress polynomials in $1+y$ throughout this count. Each path has the basic site cost $\sqrt a\,h^{-2}$ after root weights. A ray occupies a box with $h\asymp 1/a$. Each clover has cost $h^{-2}$ at a fixed positive physical width. An assigned equation incurs $a^{-1}$ in addition to the basic cost and receives $a^{5/2-\delta}$ from its column. An assigned ordinary row receives $a^{5/2-\delta}$. Hold these adjustments until the end.

Choose one witness arrow at each vertex, including a possible fixed target. For an upper bound sum over the finite choices of target labels. Delete vertices with no incoming arrow first. A grid with a given target costs
$$
    \sqrt a\,h^{-2}\min(h^4,M_0)\le \sqrt a\, M_0^{1/2}
                       \le C a^{3/8}.
$$
A ray costs $O(a^{9/4})$ and a clover $O(a^{7/4})$. Without rays the number of available target ends is polynomial, giving $a^{1/2}$ per path. The measured graph has already been bounded outside the positive integral, so its nonaxial turns do not enter this count.

In a cycle of length $s\ge2$, with $n$ path vertices, drop the outgoing arrow of a smallest box. The bare width cost is bounded by
$$
     h_1^4\prod_{i=1}^s h_i^{-2}
       =(h_1/h_2)^2\prod_{i=3}^s h_i^{-2}
$$
in increasing width order. There is a factor $a^{n/2}$, with a loss $a^{-1/4}$ at most once per retained arrow **into a ray**. For $s\ge3$ and $r>0$ rays, at least $\max(1,r-2)$ of the remaining inverse squares have macroscopic widths, paying for all $r$ losses. A two-cycle with two path vertices has at most one loss, giving $a^{3/4}$. In a mixed two-cycle of a ray and a clover leave the clover site free, retaining the arrow into the clover. Both widths are macroscopic so the ratio of their widths is bounded. There is no ray loss in that orientation. All other two-cycles have no loss. Hence every component gives at least $3/8$ per path, and at least $1/2$ without rays. The all-clover cycles need only a polynomial bound here. The inequalities used in the count are in [ContactWitness](../XuGap/ContactWitness.lean).

Applying this count and the column adjustments to the first integral in (4) gives exponent
$$
       2(3m_A/8+15b/8+23c/8+2\ell_A/5)-\epsilon .
$$
The second gives $2(3(m-m_A)/8+2(\ell-\ell_A)/5)-\epsilon$. Taking the square roots proves (3). All losses in these formulas can use arbitrarily small fixed positive exponents by first dividing a target loss among the finitely many factors. No positive gain in the count depends on the spacing between a physical root and another site.


## 4. Restoring the physical row

Take the expansion of Near (6). Fix the shifts and physical root, and for a cubic fix the relative offsets of its two kernel ends. The remaining $3-k$ coordinates, or $1-k$ for a linear term, are precisely the additional bare coordinates allowed in §3. The direct row entries and grouped kernel can be removed by their deterministic bounds after applying the exterior norm at these fixed sites. They do not enter the signed witness count. There is no summation over a spectator's sites by an absolute bound before gaining (3), except for the scalar rows already bounded by their polynomial envelopes.

For the cubic, use the original $Z_Ng_0^2/(4h_Nt_N)$ in field order, with both tangent placements and the exact opposite signs of $Z_N\mathcal E_2$ and the sixth breaking. Modulus (3) bounds this by $C a^{-1/2}\beta_N^{-1/2}$. Triple (3) gives the summable kernel $C\exp(-c(|l|+|m|))$ **after** grouping the overlap expansion. The same bound covers the open and trace contractions of Super (9a) by summing the relevant subset of offsets. Neither a partial absolute expansion of the sign kernel nor an additional factor $1/2$ enters. For the remaining linear rows use Force §2, lines 145–255. The truncated site sum of kernel suprema is $C_\epsilon a^{-1/2-\epsilon}$ when based at the root or the distinguished slot. This suffices for $k=0$ or $1$. The discarded chains and differentiated collar tail are restored with errors smaller than any required power by the same section. In the latter estimate one first uses its positive changed-face upper bound with the original denominator. Expanding the remaining fixed lists into coordinates costs at most a polynomial in $1/a$. The logarithmic derivative alone has no asserted uniform supremum. These truncations affect only estimates of insertions.

A direct equation contributes $a^{-1/2}v$, and an ordinary shift contributes $\sqrt a\,v$. Before their half-powers the absolute site envelopes have counting square norm $O((1+y)^C)$ by Element §2 and Profiles (2). Their suprema are bounded by the same expression. Thus the root sum costs at most
$$
 C(1+y)^C
 \begin{cases}
 a^{-4}, & k=0,\\
 a^{-2}, & k=1,\\
 1, & k=2,3 .
 \end{cases}
$$
For $k=1$ use Cauchy–Schwarz against one on the root torus. At $k\ge2$ use it on two translated rows and take the supremum of a third. The bound does not require the number of widths to stay fixed. For any assignment, (3) gives at least $15e'/8+3u'/8-\epsilon$ on the complementary paths. Combining the root cost with $a^{j-(k+1)/2}$ proves (1). This reasoning uses the original signed ordered coefficients, with all occurrences of a scalar touching $L$ excluded together. The retained reader has fixed norm by Element §3. It is placed after this estimate.

For completeness, minimize the guaranteed credit over possible direct assignments. Because an ordinary shift gives eight eighths while losing at most three, the worst lower bound at fixed $k$ is
$$
     15\max(e-k,0)+3u-p(k).
$$
It suffices that this be strictly positive for $k=0,1,3$, as the $k=3$ test dominates $k=2$. The resulting three inequalities are
$$
   5e+u\ge13,\qquad 5(e-1)_+ +u\ge9,\qquad 5(e-3)_+ +u\ge6.
$$
They are equivalent to the table in §1. This equivalence concerns this upper-bound argument with unrestricted extra labels. It supplies no necessity for a physical limit. Any strict margin is at least one eighth. Choose the total loss $1/16$. Sum the fixed number of source assignments, keeping the signs in the actual coefficient. The resulting estimate is uniform at the prescribed resolution, including on the completed row balls. The same limit applies to the inverse as explained in §2. [ContactLimit](../XuGap/ContactLimit.lean) proves the passage from bounds on these assignments to convergence in a normed space, taking $r=a^{1/16}$.

A useful refinement holds when every unpaired transported path in the expansion is on a grid. Then use $16e'+4u'$ in place of $15e'+3u'$ in (1). With the same rule of strict positivity the sufficient threshold pairs become $(0,10),(1,7),(2,5),(4,1),(5,0)$. This follows by checking $4e+u\ge10,\ 4(e-1)_++u\ge7,\ 4(e-3)_++u\ge5$. At equality of the original exponent with zero the argument still has a subpower loss. In particular one unconsumed equation grid after a pure three-equation shift does not qualify by itself.

## 5. Restricted complements and diagonal moments

Now take $k=3$. Let $J$ be the three consumed labels and $R=L\setminus J$. Removing $J$ and the physical row leaves precisely the coefficient of (2) at $\theta=0$, times the scalar forms on the remaining labels. Denote by $T_R(o)$ the remaining coefficient, with scalar records touching $R$ prohibited and each designated direction multiplied by its actual near function at root $o$. Use $T_\varnothing$ for the unrestricted centered coefficient. Only the directions from (2) receive these weights. For $R\ne\varnothing$ no scalar-only assignment survives.

For every fixed $\epsilon>0$,
$$
\begin{split}
 \sup_o \int |Y| \|T_R(o)\|\,d\lambda
       &\le C_\epsilon a^{3/8-\epsilon} \qquad(R\ne\varnothing),\\
 \int |Y|\,\|T_\varnothing-[Z_{\rm c}]_{K\setminus J}T\|\,d\lambda
       &\le C_\epsilon a^{3/8-\epsilon}.                         \tag{5}
\end{split}
$$
Indeed (3) pays for any unpaired path or nonempty centered local list. A record with only local output multiplications beyond the scalar entries is treated by retaining one multiplication against the entire ket. Complement (4) gives $2/5-\delta/2$ with $|Y|$. The other local rows have subpower cost by Element (3). A remaining scalar-only term in the difference has a fine ordinary pair and gains a whole power $a$. The leading coefficient itself has bounded integrated norm by Table (1), (3) and Complement (2) at the empty list. Use (3) for the stronger $15e'/8+3u'/8-\epsilon$ when $R$ contains counted paths. The estimates are uniform at each root. There is no exchange of a supremum with an integral.

Keep the exact local moments of Triple (6), differentiating the smooth joint test only. The relevant degree $r$ is 0 or 1 when $j=0$, and 0 when $j=1$. For $j\ge2$ the raw term itself tends to zero by Triple (7) and (5). The first derivative contributes its actual $a l^\mu$ or $a m^\mu$ factor. The Taylor error at the stated orders costs $C\beta_N^{-1/2}$ by Triple (3)–(7) and the per-root bound (5), with an additional $a^{3/8-\epsilon}$ if $R\ne\varnothing$. In fact at fixed $l,m$ the deterministic envelope product is summable by counting Hölder at exponent 3 before the kernel offsets are summed. For fixed $q$ replacing the bumps on $L\cap J$ by one costs $O_P(a^P)$ for each $P$, by the simultaneous plateau and the exponential kernel tail of Triple (8). These statements also show directly that the inverse summands missing a consumed label are smaller than every power. The remaining bump restrictions on $R$ persist in the other inverse terms.

Here $T_R$ refers to a forward designation, with the overall sign and the consumed bumps kept outside it. In particular $T_\varnothing$ is unrestricted in that formula. For a single inverse term with $D\supseteq J$, put $R=D\setminus J$ and $K'=K\setminus J$. In addition to the consumed bumps the exact complement is
$$
     \sum_{S\subseteq K'\setminus R}(-1)^{|S|}T_{R\cup S}(o).
$$
Thus even for $D=J$ the complement retains the away factors. When $R=\varnothing$ the change from $T_\varnothing$ is $O_\epsilon(a^{3/8-\epsilon})$ **before** the physical moment. For $R\ne\varnothing$ every summand obeys (5), including any stronger count on $R$. The estimates (6)–(7) follow by this finite expansion. Exact unrestricted restoration requires summing the inverse designations on the remaining labels. Keep the full expression when the moment can grow.

This also clarifies the notation in the definition of the forward designation. If the starting index $B$ is already nonempty, require $B\subseteq A$, $D\subseteq A\setminus B$, and replace $A\setminus D$ by $A\setminus(B\cup D)$ in the product of away factors. A missing consumed label kills this inverse term on the plateau only if it is missing from $B\cup D$.


## 6. A single broad leg and distributed width weights

Write $d_*=2-j-r$ for a leading moment of degree $r$. For the whole raw triple use $r=0$. Suppose just one of the three transported columns has all its ternary sides at least $H$ in bond units. Other transported columns may range over their complete unit balls. A fixed extra grid or ray with the stated $C a^2$ envelope qualifies as a broad leg at $H\asymp a^{-1}$. In estimates with no requirement on either other row, the fixed-$q$ complementary scalar correction or remainder keeps the same bound regardless of which label supplies the broad leg.

**Single-leg estimates.** With $R=\varnothing$, the whole raw term and each indicated moment are bounded in variation by
$$
        C\beta_N^{-1/2}a^{-d_*}H^{-2}.                           \tag{6}
$$
The error of changing the complement to $[Z_{\rm c}]_{K\setminus J}T$, and the entire term with $R\ne\varnothing$, have instead the bound
$$
        C_\epsilon\beta_N^{-1/2}a^{-d_*+3/8-\epsilon}H^{-2}.       \tag{7}
$$
Use the larger exponent $15e'/8+3u'/8$ instead of $3/8$ when available for $R\ne\varnothing$.

For (7) take the supremum of the broad leg, at most $C H^{-2}$ by Triple (1) at $p=\infty$, and apply counting Cauchy–Schwarz to the two other deterministic envelopes. Their polynomial cost fits an arbitrarily small loss. Apply (5) at each root with its shifted positions fixed, then sum the deterministic bounds. For (6) this gives the error at strictly smaller order. On the remaining term, the measure is $|\rho_t|$. Keep **each whole shorter column** under the site norm. At fixed offsets use the inequality
$$
 \sum_o |v_1(o)|\,|v_2(o+l)|\,|v_3(o+m)|
       \le \|v_i\|_\infty \prod_{j'\ne i}\|v_{j'}\|_2
$$
for the broad leg $i$, after translating the indices as required. The fields' actual $L^p(|\rho_t|)$ counting-square norms are bounded for every finite $p$ by LocalTriples (5) and Table §4. This is where replacing the other two columns by deterministic absolute envelopes would lose a logarithm. The moments of $Y$ and $[Z_{\rm c}]_{K\setminus J}$ are bounded by Complement (2) and Table (3). Apply Hölder on this one measure, then sum the grouped kernels with their offset moments. This proves (6). Multiplication by a joint bounded site weight on the consumed slots is harmless as long as the weight does not select individual summands of the shorter columns. Fixed-resolution joint tests admit the expansion of §2.

At $j=0$ the raw term thus vanishes with a single leg of fixed positive physical width. At $j=1$ a single $H\ge a^{-1/2}$ suffices. The same latter bound applies to the first moment at $j=0$. For (7) alone one may take $H\ge a^{-13/16-\delta}$ if $d_*=2$, or $H\ge a^{-5/16-\delta}$ if $d_*=1$, for any fixed $\delta>0$. With one remaining designated equation path and $d_*=2$, $H\ge a^{-1/16-\delta}$ suffices for raw vanishing. Choose the loss in (7) smaller than $2\delta$. For the unrestricted coefficient, an accurate scalar replacement leaves its actual scalar multiplied by the **same link-dependent moment**. Taking the moment's separate vacuum mean is an additional problem.

**A distributed condition on fixed completed data.** The following version accommodates infinitely many shrinking physical widths on every leg. For nested tree rows define, with $u=ah$,
$$
   F_i(s_i)^2=\sum_{h,X}u^{-2s_i}|w_{i,h,X}|^2,\qquad
       s_i\ge0,\qquad s_1+s_2+s_3=d_* \in\{1,2\}.                \tag{8}
$$
The $s_i=0$ norm is the original first square budget. Retain the original second budget. A finite positive weight in (8) is an additional condition on the data. For $d_*=1$, or if at least two $s_i$ are positive, the original moment has variation at most
$$
        C\beta_N^{-1/2}\prod_i F_i(s_i).                           \tag{9}
$$
For $d_*=2$ with only one positive weight, the bound is $C\prod_i F_i(s_i)$ and convergence to zero holds for a fixed finite-$F_i(2)$ row in that position, uniformly over the other two unit balls. In particular (8) with $d_*=2-j$ proves vanishing of the actual **raw triple** in these classes, for every designation.

To prove this, expand only by leaders. Give each width tuple to its first maximum, say leg $i$ of side $h$. Keep the two other rows summed over $h'\le h$ or $h'<h$ according to the tie. This is an exact multilinear partition, with no change to their link or site arguments. The graph and complement use only the remaining labels. Define
$$
   f_i(h)=(ah)^{-s_i}\big(\sum_X|w_{i,h,X}|^2\big)^{1/2},
   \qquad
   b_l(h)^2=\sum_{h'\le h}(h'/h)^{2s_l} f_l(h')^2.
$$
At this fixed leader the supremum is bounded by $h^{-2}(ah)^{s_i}f_i(h)$. The shorter partial sums have counting-square budgets at most $(ah)^{s_l} b_l(h)$ each. LocalTriples (5) applies separately to these actual partial columns, with the same uniform constant. The proof of (6) gives, after the factor $\beta_N^{-1/2}$, the bound
$$
       \sum_h h^{d_*-2}\, f_i(h)b_l(h)b_m(h),\qquad \{i,l,m\}=\{1,2,3\}. \tag{10}
$$
The error and every term with $R\ne\varnothing$ have the additional small factor from (7). Indeed deterministic square envelopes for the partial columns lose only polynomial factors in $1+y$. For $d_*=1$ use Cauchy–Schwarz with $\sum h^{-2}$ and $b_l\le F_l$. For $d_*=2$ and one shorter exponent $s_l>0$, sum the geometric progression in the other order to obtain
$$
        \sum_h b_l(h)^2\le (1-3^{-2s_l})^{-1}F_l^2.
$$
Use Cauchy–Schwarz on $f_i,b_l$, bounding $b_m$ by $F_m$. This proves (9) whenever two exponents are positive, since every leader then has a positive shorter exponent. [ContactWidth](../XuGap/ContactWidth.lean) verifies the leader partition, geometric summation, short-leg energy and summation inequalities.

In the exceptional case $s_i=2$, $s_l=s_m=0$, the remaining leader sum is bounded by $C\sqrt{1+y} F_i F_l F_m$. The prefactor $\beta_N^{-1/2}$ gives a uniform bound. A finite set of fixed physical widths in leg $i$ has limit zero by (6). The $F_i(2)$ tail can be made uniformly small by the bound just proved. This proves the stated fixed-row limit, with no assertion of uniform decay over its entire weighted unit ball. The same proof works for a family with uniformly small weighted tails.


## 7. What remains when the bounds give no positive power

The triple and double in the examples below are actual assignments. For a pure three-equation shift with no further designation and all three tree legs concentrated, the value and first moment still multiply the exact complementary coefficient. The raw envelope permits $a^{-2}\beta_N^{-1/2}$. With one extra designated equation the guaranteed path factor in (3) only changes this to $a^{-1/8-\epsilon}\beta_N^{-1/2}$ when rays are allowed. A no-ray upper estimate reaches the power zero before loss. These are open cases, including the correlations of the leading coefficient with the measured history. For a pure double hit the surviving centered slot is still present when no other designated paths give a gain. No claim is made that a divergent permissible size is attained on the signed law.

The concentrated fixed row in Historical, with one cell of side $u_j=3^{-j}/32$ and weight $1/j$ at each scale, remains outside every positive weighted norm in (8). Theorem 1 permits that row at **every** path position under its count hypotheses. Theorem 2 also permits it on **both** shorter legs of (6). The example shows why truncating the widths without an estimate on the individual terms would not prove the other cases.

The exact positive inverse and the finite Taylor identity alone do not imply identification of any such remaining moment. In particular a new subtraction equal to the old diverging term, or pairing a low-order cutoff coefficient with an independently limited history, has not been used. General simultaneous microscopic equations, the unbounded family of separate renormalized contacts, and the E10.2 acceptance decision remain separate questions. The full U04 interacting source construction also requires the analytic inputs assumed here.
