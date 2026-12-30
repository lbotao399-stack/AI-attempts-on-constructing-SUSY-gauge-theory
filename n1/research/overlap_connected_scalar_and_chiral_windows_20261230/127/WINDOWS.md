# How many translations does the obstruction need?

## The same label and the same selection

Work under **Common** 48–96, **Limits** 54–111, **Symmetry** 175–177 and 446–459, **Sectors** 41–49 and **Descent** 146–167. Take the original massless SU(2) adjoint half-overlap, four antiperiodic spin axes, periodic links, trivial imposed center, zero angle, the given collar and orientation, all saturated contributions and one integrated vacuum. The physical bare data agree on the common schedule. Use the same selected zero-energy-density functional throughout. Write $i$ for the index of a retained period $d_i$, and $j$ for the index of the common depths. For an assertion $P$ the eventual quantifiers are
$$
 \exists i_0\ \forall i\ge i_0\ \exists j_0(i)\ \forall j\ge j_0(i)
 \quad P(i,j).
 \tag{1}
$$
Fixed tests and error tolerances may affect the thresholds. The limits used to get (1) are the cutoff limit at each fixed period followed by the selected period limit. Finite intersections preserve (1). A diagonal $j=j(i)$ chosen in advance need not satisfy the inner thresholds. Conversely (1) for every neighborhood does not imply the existence of every inner limit.

For an explicit check of the diagonal issue take an arbitrary increasing $j(i)$ and a cell model with zero extracted scalar. At $j\le j(i)$ use independent fair signs, one per cell. At $j>j(i)$ use one common fair sign on all cells. Both laws are translation invariant and reflection positive. The ordered limit has $\xi=1$ and the full two-sign moment table. On the prescribed diagonal all connected coefficients for distinct cells vanish by independence. This example concerns only the quantifiers.

Take the same chiral bilinear $\varphi=\mathsf M_+$ in every slot, with the actual reference conversion $a_r^{-3}h_r^2$, inverse columns and density factor of **Products** 62–97, 158–203. The numerical fit is held fixed when differentiating. The representative can mix the two bilinear chiralities. Both have charge $2\bmod 4$ (**Anomaly** 188–218). The product theorem **Charge** 127–139 and the index selection **Anomaly** 55–90 give exact zero for every odd-length moment and numerical scalar on these labels. This also kills the one-point centering in **Symmetry** 58–69. Reflection can exchange $\varphi$ and $\bar\varphi$. A reflected pair is a different correlation from the same-chirality pair here.

Use smooth profiles of integral one in cells of side $\ell=3^h/2$ with common faces, as in **Limits** 289–324. Choose the side and positive margins to meet that geometry. Keep the root at a fixed spatial center. Take distinct fixed time cells for all labels and a spare spectator, and the same relative spatial center in each cell. Translate the $k-1$ followers in space by $\ell x_b$ independently. For $M=d_i/\ell$ the grid of centered representatives is
$$
 X_i=\big([-M/2,M/2)\cap\mathbb Z\big)^D,\qquad D=3(k-1).
$$
It fits for sufficiently large retained periods. Equal spatial offsets in different slots are allowed, since their time supports remain separated. Distinct offsets in one slot count once modulo $M$. Each fixed finite window of the infinite grid embeds eventually with the prescribed lifts. Profiles and margin bounds are independent of location. **Products** 596–655 and **Translations** 242–272 give ordinary products on these disjoint supports, consistently on every sublist. The translation correction vanishes for these connected coefficients.

Write $A$ for the original integrated normalized source polynomial in distinct commuting square-zero variables. Set $A=e^W R$, where $W$ is the sum of the marked scalar remainders $W_s-W_s^{\rm loc}$ with zero body. Retain the exceptional correction $-(1-\chi)f(1)$ when extracting $f(1)$ from $\chi f$ (**Local** 362–386). Both $A$ and $R$ have body one. No configuration-dependent inverse enters, including at zero microscopic vacuum density (**Reflection** 588–610, 652–674). For the full set $I$ write
$$
 K(x)=[I]\log A,\qquad w(x)=[I]W,\qquad T(x)=[I]\log R=K(x)-w(x).
 \tag{2}
$$
The finite logarithm is **Translations** 207–227. All coefficients are evaluated on a single placement and regulator pair. Coefficients of $\log A$ are multilinear in the marked profiles since each contributing partition uses each label exactly once.

## What pays the scalar subtraction

Here is a direct audit of [110, (3)–(5)](../110/PROOF.md#L36). For $k=4,5,6$, $w_I=4-k$ in **Products** (2). Diagonal scalar subtraction vanishes by separation. Let $m_s=a_0/a_s$, $r_s=m_s^{1/20}$. Keep the required grouping on recorded supports before charging absolute costs (**Connected** 45–78). The cover-exponent-two cost per integration root is at most $C m_s^{-k+1/20}$ by **Products** 296–326 and 503–513. This is a fixed-list operator bound with uniform profile norms. The number of possible integration roots at cover $n$ for **one tuple** is at most $C a_s^{-4}(1+n)^4$, by proximity to the fixed root profile alone. In fact each contributing support must reach an argument in every group, with diameter at most $C(1+n)m_s^{-19/20}$ in physical units (**Columns** 398–411, **Products** 555–563, 657–696). The count on a lifted box bounds the count on the torus.

After the cover weight is removed the cost is at most $C r_s(1+n)^4e^{-2n}$, since $m_s^{4-k}\le1$. A nonzero cost implies both $r_s^{19}\le C(1+n)$ by the time separation and $\rho(x)=\max(0,\ell\|x\|_\infty/H-1)\le n$ by the spatial reach for a fixed sufficiently large $H$. There are at most $C(1+n)^D$ possible tuples. Multiplying by $e^{\rho/2}$ and using $r_s\le C(1+n)r_s^{-18}$ costs at most
$$
 C r_s^{-18}(1+n)^{D+5}e^{-3n/2}
 \le C' 3^{-9s/10}e^{-n/2}.
$$
The two sums converge. Consequently
$$
 \sum_{x\in X_i} e^{\rho(x)/2}|w_{ij}(x)|\le C_k .                 \tag{3}
$$
At a retained start $t$ the difference on $s<t$ has the extra factor $r_s/r_{t-1}$, and $r_s^{-18}\le r_{t-1}^{-1}r_s^{-17}$ on $s\ge t$. This gives the claimed $O(r_{t-1}^{-1})$ change of start for the extracted sum, with the aligned comparisons of **Products** 573–594. Finitely many early levels cost a fixed constant. This argument never pays for taking absolute values inside a required grouping or for the integrated $T$ by itself.

## Constancy and the square

The separated chiral identity is stronger than simultaneous translation invariance. The Ward identity and the mixed anticommutator of **Symmetry** 109–131 make the derivative in **each** chiral argument vanish, by **Sectors** 426–446. There the other chiral arguments are annihilated by the barred charge. The value is found by separating one factor in space, taking the weak translation limit to the invariant projection and repeating in the remaining word (**Sectors** 448–458). This is a continuum calculation. The resulting identity (6) of **Sectors** 128–154 and the smearing rule **Operators** 435–445 give
$$
 \omega\!\left(\prod_{a\in B}\varphi(f_a)\right)=\int v^{|B|}\,d\mu,
 \qquad \int v\,d\mu=0 .
$$
The mean vanishes also by the measure-preserving sign symmetry of **Sectors** 460–478. **Descent** 146–167 supplies the additional fact $v^2=\xi$ almost everywhere. [A bounded four-value example](EXAMPLES.md#the-second-moment-alone) shows why $\int v^2\,d\mu=\xi$ alone would be insufficient. Use **Application** 144–189, 344–353 only when importing the stronger physical input $\xi>0$ for its selection.

Assume $\xi\ne0$, choose $c^2=\xi$, and from now on evaluate (2)–(3) with $Y=\varphi/c$. The constant $C_k$ absorbs this fixed rescaling. The normalized limiting moment is one on even sublists and zero on odd ones. At a fixed point $x$ let $m_B$ be the finite normalized sublist moment. The exact partition formula is
$$
 K_I=\sum_{\pi\in\mathcal P(I)}(-1)^{|\pi|-1}(|\pi|-1)!
                                    \prod_{B\in\pi}m_B .        \tag{4}
$$
Indeed the logarithmic term with $b$ factors counts each partition into $b$ blocks $b!$ times and divides by $b$. Only even blocks survive. For $k=4$ this gives $1-3=-2$ in the limit. For $k=6$ it gives $1-15+2\cdot15=16$. For odd $k$, (2) is identically zero at every admissible regulator, including after extraction. In original units the two even limits of $K$ are $-2\xi^2$ and $16\xi^3$. No limit of $w$ was used.

## A finite same-period inequality

Let $p_4=-2$, $p_6=16$, and $t_x$ bound the absolute errors $|m_B-1|$ on the nonempty even sublists of $I$ at $x$. Then
$$
 |K_I(x)-p_k|\le E_k(t_x),\qquad
 E_4(t)=7t+3t^2,\qquad E_6(t)=91t+105t^2+30t^3.                 \tag{5}
$$
For four labels expand the three pair products. For six, write $m_B=1+e_B$. In (4) there are fifteen terms $-m_P m_{I\setminus P}$ indexed by pairs $P$, and fifteen matchings with coefficient $2$. Each pair occurs in three matchings. Its linear coefficient is $-1+2\cdot3=5$. The linear absolute cost is $1+15+75=91$, the quadratic cost is $15+2\cdot15\cdot3=105$, and the cubic cost is $30$. Both bounds can be attained as absolute **error** bounds on unrestricted even tables by choosing $e_2=t,e_4=-t,e_6=t$. No such extremizer is assumed physical.

For any $F\subset X_i$ and any weights $a_x\ge0$,
$$
 \left|\sum_{x\in F}a_xT(x)-p_k\sum_{x\in F}a_x\right|
 \le \sum_{x\in F}a_x E_k(t_x)+C_k\max_{x\in F}\big(a_xe^{-\rho(x)/2}\big).
 \tag{6}
$$
Take $F$ nonempty. This follows from (2), (3), (5) and the triangle inequality. The same right side bounds the absolute error of $\sum_F a_x|T(x)|$ from $|p_k|\sum_F a_x$. For example $t_x\le1/10$ gives $E_4=0.73$, $E_6=10.18$. Thus any window of such placements requires an unweighted absolute budget of at least $1.27|F|-C_4$ or $5.82|F|-C_6$. Equivalently a budget $B$ allows at most $(B+C_k)/(|p_k|-E_k(t))$ placements with $t_x\le t$ whenever the denominator is positive. This uses no limit.

## Which repetition, and which growth?

1. **One relative displacement suffices.** Hold the root and all except one follower fixed. Translate that follower to $n\ell e_1$, $1\le n\le L$. Prescribe $L$ first and work after $M>2L$. For these finitely many tuples and their sublists use (1) simultaneously. The signed sum on that window has modulus at least $(|p_k|-\epsilon)L-C_k$ eventually. The absolute sum over the full roster dominates it. Given a budget, first enlarge $L$, then take the regulator tails. A still weaker sufficient scalar input would be $o(L)$ total absolute cost on these windows. No rate of sector clustering, absolute interchange, equality of different finite placements or convergence of the scalar is needed. A sparse infinite family of distinct relative placements also suffices.
2. **Common translation has a different count.** Translating every slot together preserves the finite full coefficient on the microscopic lattice by **Translations** 111–155, 180–186, 242–272. It gives only one relative arrangement after fixing the root. The source explicitly warns about extracted scalars at the fine mesh. Repeating a residue modulo $M$ or relabeling a tuple adds no new rooted placement. With a common shift of the followers alone, relative to a fixed root, there can instead be three free spatial coordinates.
3. **A sharp fixed-box requirement.** Let $F_R=[-R,R]^D\cap\mathbb Z^D$ for integer $R$ and $N_R=(2R+1)^D$. For each fixed $R$, on the ordered tails the error in either $|\sum_{F_R}T|$ or $\sum_{F_R}|T|$ from $|p_k|N_R$ is at most $C_k+\epsilon$, for any $\epsilon>0$. Simply use (6) and make the *sum* of the finitely many errors smaller than $\epsilon$. Thus both ordered lower and upper limits have leading term $|p_k|N_R$ with an additive $O(1)$ as $R\to\infty$. In original units multiply by $|c|^k$. The exponents are $9$ and $15$. If only $b$ independent spatial coordinates are used in an injective grid, replace $D$ by $b$.
4. **A single product detects the growth.** For each follower take $g_{b,R}=\sum_{y\in[-R,R]^3\cap\mathbb Z^3} f_b(\,\cdot-(\ell y,0))$. Distinct translates for that follower have disjoint closed supports with margins. For each fixed derivative order the supremum norm is unchanged. Different followers stay in distinct time slabs. Multilinearity of (2) evaluates the coefficient on these $k-1$ sums and the original root as $\sum_{F_R}T$. Hence any bound on this class using only those derivative suprema needs the same growth in its support-dependent constant, up to fixed profile norms. The follower integrals and $L^1$ norms grow. A unit-mass or averaged-source bound would be a different assertion.
5. **Regulator-dependent windows.** Formula (6) still applies. For instance if the mean of $E_k(t_x)$ over $F_{ij}$ is $o(1)$ and $|F_{ij}|\to\infty$, both sums divided by $|F_{ij}|$ tend to $|p_k|$. Fixed-test convergence provides no such estimate at $R\asymp M$. [A reflection-positive family](EXAMPLES.md#arbitrarily-slow-growth-in-the-period) gives arbitrarily slow divergence with the same fixed-window limits. There is also no conclusion about the signed sum on the entire torus from its value on a subwindow.

Finally, for a nonnegative weight on the infinite grid with divergent total mass, choose finite windows of arbitrarily large mass. Outside a fixed ball (3) bounds $|w(x)|$ individually by $|p_k|/4$. On each such fixed window make $|K(x)-p_k|<|p_k|/4$ by (1). The weighted absolute sum of $T$ then diverges in the ordered sense, even for unbounded weights. For a summable weight the uniform boundedness in [the sign review](SIGN.md#the-unweighted-tail) suffices. This proves the threshold $p>D$ for $(1+\|x\|_\infty)^{-p}$, with the geometry of the actual roster determining $D$.

## Extension to every fixed even order

The same analytic inputs give a separate obstruction for each fixed even $k\ge2$. This extension uses the arbitrary finite lists in **Limits** 72–111 and **Products** 99–136. Allow constants, the required depths and the number of separated time cells to depend on $k$. The normalized limiting connected coefficients $p_k$ are the formal exponential generating coefficients of $\log\cosh z$, by (4) applied to the even moment table. If $\tanh z=\sum_{m\ge1}b_m z^{2m-1}$, then $b_1=1$ and
$$
 (2m-1)b_m=-\sum_{\substack{r+s=m\\r,s\ge1}} b_r b_s\qquad(m\ge2)
$$
by differentiating. All terms on the right have the same sign $(-1)^{m-1}$ by induction. Thus $p_{2m}=(2m-1)!\,b_m\ne0$. This is a formal series identity at each degree and requires no analytic radius uniform in degree.

For the scalar proof the factor before the cover decay and the position counts is $m_s^{4-k+1/20}$. On a contributing shell the separation pays $m_s^{19/20}\le C(1+n)$. Consequently even at $k=2$,
$$
 m_s^{4-k+1/20}\le C'(1+n)^4 m_s^{-9/10},
$$
since $4-k+1/20+9/10\le 59/20<4\cdot19/20$. All remaining powers of $1+n$ are fixed for fixed $k$ and are summable against the spare cover exponential. This gives (3) with a new $C_k$. Continuity of (4) on each finite window now gives the same leading law $|p_k| (2R+1)^{3(k-1)}+O_k(1)$ for the ordered lower and upper limits in the normalized test. The explicit finite errors in (5) and the reviewed Lean bounds have their original degree restrictions.
