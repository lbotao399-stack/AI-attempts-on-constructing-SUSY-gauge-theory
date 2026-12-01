# Two physical fermion blocks with extra sites retained only on bad cells

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation from `1dec2f734acd24323f1c1f3977eba4dd7d88e57f`. At fine side $N=9n$ use the original thermal Wilson matrix $D=D_W(m)$, both actual October gauge transitions and the two centered fermion averages $Q_1,Q_2$. Integrate the terminal fermion. On each history retain its $12n^4$ terminal components. Retaining all $972$ intermediate components on each failed nine-cell gives the faster contact decay below. One center of 12 components per failed cell suffices at all three target masses; at the running masses the last construction needs even these centers only on a rare event. The resulting exact Pfaffian carries the entire physical sign. With the sources on those retained variables, the error in the original Ward products at $N/3$ has a strictly negative exponential rate in their Wronskian units.

**Exact elimination.** Denote the three fermion layers by their times of introduction, with the three site charges forming the direct-sum charge $C$. The full quadratic matrix is
$$
 \begin{pmatrix}
 D+Q_1^*Q_1 &-\sqrt3 Q_1^*&0\\
 -\sqrt3 Q_1&3I+Q_2^*Q_2&-\sqrt3 Q_2^*\\
 0&-\sqrt3 Q_2&3I
 \end{pmatrix}.                                                         \tag{1}
$$
The product of the two normalized Berezin kernels has scalar $3^{-6(V_1+V_2)}$, where $V_1=(N/3)^4$ and $V_2=n^4$. Translating the last two integration variables successively gives exactly the bare fine generating polynomial. In particular its charge-normalized vacuum $P_D$ is the normalized Pfaffian of (1) times this scalar. The [single-step identity][single] fixes the convention at each step.

Let $\mathcal B$ be the set of bad nine-cells from the [original sampled test](rare_centers.md). Freeze the gauge fields and the original first site and bond tags before selecting it. The eliminated variables are all fine sites and all intermediate sites on its complement. In this ordering write (1) as
$$
 \begin{pmatrix}A&B\\B^*&H\end{pmatrix},
 \qquad S=H-B^*A^{-1}B .
$$
All off-diagonal couplings between eliminated and retained spaces come from Hermitian Gaussian penalties. Every site is retained or deleted with its full charge block. Permuting complete sites in numerator and charge denominator gives the same orientation. Write $P_A,P_S$ for the Pfaffians divided by their corresponding charge Pfaffians. The [cell comparison](rare_localization_review.md) gives, throughout $|m|\le1/2592$,
$$
 \operatorname{Re}A\succeq c_g I,\qquad
 c_g=121997/4104000 .
$$
In a good nine-cell the local joint form has this floor. In a bad cell the remaining fine form has floor $2/49-1/2592>c_g$. The intercell fine kinetic edges restored after summing are nonnegative. Thus $P_A>0$ by the original real charge symmetry and the strictly accretive homotopy to identity. In particular
$$
 P_D=3^{-6(V_1+V_2)}P_AP_S
$$
on **every** history, including physical zeros. If $J$ includes the original fine space in the eliminated one, the [complementary convention](first_coarse_ward.md) gives
$$
 P_D D^{-1}
 =P_D J^*A^{-1}J+
  3^{-6(V_1+V_2)}P_A\,J^*A^{-1}B(P_SS^{-1})B^*A^{-1}J.                  \tag{2}
$$
This is block inversion at invertible matrices. For a fixed field and fixed tags the cell set is independent of the test mass. The fine determinant is a monic mass polynomial, $A^{-1}$ exists on the cap, and the charge-stripped complementary coefficient $P_SS^{-1}$ extends through its zeros. Continuity proves (2) there. Every full physical source row can be evaluated from (2) before gauge integration. The retained space may vary between histories.

**Separated contact.** Assign to each fine slot its periodic temporal distance from the fine source sheet and to each eliminated intermediate slot the distance of its embedded fine center. Conjugate $A$ by $q$ to the power of this distance, $q>1$. The Wilson shift costs at most $q-1$ on the fine subspace alone, since the two directed hops act on orthogonal spin ranges. The first penalty is the squared norm of $Q_1x-\sqrt3y$, with zero extension in omitted slots. Its matrix is positive, has norm at most four, and lies within three-cells of temporal diameter two in fine units. The second Gram has norm at most one and lies between intermediate centers of temporal diameter six. On a positive block of norm at most $M_0$ and log-weight spread at most $2b_0$, the [centered even-commutator calculation](first_coarse_ward.md) bounds the Hermitian loss by $(M_0/2)[\cosh(2b_0)-1]$. Consequently at $q=45/44$ the tilted real floor is at least
$$
 c_g-(q-1)-(q^2+q^{-2}-2)-(q^6+q^{-6}-2)/4>1/2500.
$$
This gives $\|J^*A^{-1}J\|\le2500(44/45)^t$ between any two fine time sheets of periodic separation $t$. No source averaging or eigenbasis alignment enters.

Let $P_{\rm ret},\widehat\delta_{\rm ret}$ use just the last term in (2) in all six original rows, retaining both independent histories. At $m=1/2592$ put $M=\log(2593/2592)$. At $m=\pm12/(25\beta)$ put $M=0$ for the speed-$N$ estimate. At $\beta=4\log N/K$ with fixed $K>0$, the [physical Wronskian and vacuum estimates](first_coarse_ward.md) and the two-row subtraction there give
$$
 \limsup_{N\to\infty}\frac1N\log\!
 \frac{|P-P_{\rm ret}|+|\widehat\delta-\widehat\delta_{\rm ret}|}
      {Z_m^2\lambda_{\min}\mathcal W(N/3)}
 \le -\frac{\log(45/44)-M}{3}<0 .                                       \tag{3}
$$
Here $P,\widehat\delta,Z_m$ are the original numerator, fitting determinant and signed vacuum, and $\mathcal W$ is the original two-plane Wronskian in vacuum units. Each full row in vacuum units costs a polynomial times $e^{-Mt}$ and each contact costs a polynomial times $(44/45)^t$, also at the neighboring lags. At an allowed [terminal prescription](observed_bare_angular.md) the vacuum-unit estimate still holds. The transfer lower bound used in (3) is for the unrestricted physical ensemble.

**One center per bad cell.** Keep only the 12 intermediate components at the center of each bad cell along with all terminal components. On bad cells use the [punctured-cell integer certificate](anchor_complement.md), on good ones the same joint floor. With $P_f$ the projection onto fine slots, the new eliminated matrix satisfies $\operatorname{Re}A\succeq I/17568+(m+1/2592)P_f$. In the preceding change of weights the linear Wilson loss is supported only on $P_f$. Put $q=1+m+1/2592+1/40000$, so $1<q<1001/1000$ throughout the cap. Subtracting that loss and the two Gram losses leaves at least
$$
 1/17568-1/40000-(q^2+q^{-2}-2)-(q^6+q^{-6}-2)/4>1/60000 .
$$
The lower bound follows by inserting $1001/1000$ in both increasing loss terms. The contact bound is now $60000 q^{-t}$. The same two-history elimination satisfies (3) with $\log(45/44)$ replaced by $\lim_{N\to\infty}\log q$, strictly greater than $M$ at each target mass. Formula (2) still holds at all physical zeros. Even there the retained two-row cofactor can be nonzero.

**Number of extra sites in the physical integrals.** Put $z_1=b\beta$ for fixed $b>0$. Let $F$ be the fine bare vacuum polynomial or either full undivided original two-history Ward polynomial, with absolute value taken after the ordered products are subtracted but before integration. Use its own absolute mass to measure the fraction $|\mathcal B|/n^4$ on each history. When products are observed, take an arbitrary tuple of rooted final temporal products on each history and use the corresponding normalized absolute mark. For all sufficiently large $N$,
$$
 \mathbb E_{|F|}\frac{|\mathcal B|}{n^4}
 \le C_{b,J}\left[\frac{1+\log\beta}{\beta}+
       \frac{1+z_1+\log(1+z_2)}{\beta n}\right].                        \tag{4}
$$
An identically zero mark has zero unnormalized exceptional integral. Whenever $\log(1+z_2)=o(\beta n)$, every fixed positive threshold on the fraction has upper tail $\exp(-c\beta n^4)$, uniformly in the tuples. For unrestricted final fields the same conclusions hold by integrating the normalized transition, with the second-stiffness term omitted. Relative to the original $12N^4$ fine components, the retained fraction is exactly
$$
 \frac{12n^4+972|\mathcal B|}{12N^4}
 =\frac1{6561}+\frac{1}{81}\frac{|\mathcal B|}{n^4}.
$$
The one-center construction has fraction $[1+|\mathcal B|/n^4]/6561$. Each tends to $1/6561$ in mean under each stated absolute mark. The exact Pfaffian identity uses the full field-dependent dimension at every cutoff.

For the denominator restrict **only fine links** to identity caps of radius $\beta^{-1/2}$. The products of the Wilson plaquette weights are at least $e^{-C N^4}$ there. The actual undivided mark has great-circle degree at most 26 per fine link even on one of two histories with the other fixed. The [cap interpolation inequality](joint_pfaffian_boxes.md) has factor bounded below by $c_D r^{2D+3}$ at radius $0<r\le1$, degree $D\le26$. Applied to each fine link this recovers at least $e^{-C N^4(1+\log\beta)}$ times the full product-Haar integral of $|F|$. Every fixed fine field has observation density at least $e^{-C_J(1+z_1)n^3}$ by the [dense temporal sheet](dense_cycle_seam.md), after averaging the first normalized transition. One can fix the complete other history first and use this denominator on each nonzero fiber of its polynomial. Zero fibers give zero in both unnormalized integrals. This also gives the selected-history bound uniformly in the observation and input data of the other history.

For the numerator let $E$ be the total fine Wilson price and $B_1$ the sum of first-bond noise prices relative to their actual predictors. The [good-cell multiplicity count](running_observed_spectrum.md) gives $\beta E+z_1B_1\ge c_b\beta|\mathcal B|$. At a fraction exceeding $x$ drop the remaining nonnegative prices after taking out $e^{-c_b\beta n^4x}$. Relative to Haar the inverse one-link noise normalizer costs at most $C(1+z_1)^{3/2}$ on each of $4V_1$ intermediate bonds. Each normalized observation bridge density is bounded above by $C(1+z_2)^{3/2}$. The first conditional tags and the second uniforms have unit total probability; $F$ depends only on the fine fields. After dividing by the denominator, the tail is bounded by the minimum of one and
$$
 \exp\!\left[-c_b\beta n^4x+C_{b,J}n^4(1+\log\beta)
                     +C_Jn^3(1+z_1+\log(1+z_2))\right].
$$
Integrating this minimum over $0\le x\le1$ proves (4). The proof uses the two unmodified physical histories and their spatial sums. A signed lower margin for the retained electric and magnetic products remains necessary to infer the original endpoint signs from (3).

**At the two running endpoints the terminal sites alone usually suffice.** Fix $D_*>0$ and $z_2\le C\beta n$ for any fixed $C$. Partition the final cells into rectangles with side lengths in $[R,2R]$ in final units, taking $R$ fixed below, independent of $N$. In rectangles with more than half their cells good, eliminate every intermediate site. In the other rectangles keep the center of each bad cell. A majority-good rectangle gives the [massless joint Neumann floor](logarithmic_joint_tail.md) $a_0/R^2$, $a_0=365991/1152823688$. A failed rectangle with the indicated centers removed gives at least $1/17568$ on the massless eliminated form. The new global massless floor is at least $\min(a_0/R^2,1/17568)$. The running mass tends to zero and the three tilt losses above tend to zero as $q\downarrow1$. Consequently some fixed $q_R>1$ gives a uniformly bounded tilted inverse eventually. Formula (2) and the two-history proof give a strictly negative rate at most $-\log(q_R)/3$ in the physical Wronskian units at both running masses.

Under each original absolute fine mark used in (4), the chance of any failed rectangle, even with the other history fixed on a nonzero fiber, is at most $n^4 e^{-c\beta R^4}$. Indeed the [exterior-conditional majority comparison](logarithmic_joint_tail.md) bounds the failed local integral by extracting the Wilson and first-noise cost $c_b\beta R^4$. For the reverse comparison use its fixed fine identity and intermediate predictor caps. The current mark is a polynomial of one-link degree at most 26 in the varied fine links and independent of the intermediate variables. Each fixed-radius cap therefore loses only a constant per bond, including on fibers where the unrestricted integral vanishes. All unaffected tag and price factors cancel. As in the [observed local comparison](running_observed_spectrum.md), prescribing the final products costs at most $\exp(C_J R^3 z_2/n)$ on the affected cycles only. For large fixed $R$, this costs at most half the available volume exponent, after also paying the crossing fine plaquettes. The cap factors cost $e^{C'R^4}$ and are absorbed for large $\beta$. This gives the asserted local constant $c>0$ independent of $R$ above its threshold. Choose $4cR^4/K>D_*+5$ and take a union over all rectangles and both histories. The probability that either history needs **any** extra intermediate slot is then at most $N^{-D_*}$ eventually. The choice of $R$ and the contact rate depend on $D_*$. The rare histories are included in (2) and (3); their probability in the absolute-mark measure alone does not bound their signed contribution in Wronskian units.

Only one center per completely bad rectangle is needed in this last running-mass construction. In a rectangle containing a good cell, its local form controls both layers there. In a completely bad rectangle retain the center of its first cell in a fixed lexicographic order; the punctured-cell certificate controls the fine norm in that cell. In either case split the nonnegative rectangular massless form in halves, using one half for a fixed fine site of that anchor cell and the other for the internal fine kinetic energy and the first residual. The [one-anchor path estimate](logarithmic_joint_sign.md) then gives the rectangular joint floor
$$
 [4/3+(5/3)(4(18R)^4\,17568+8(18R)^4\,4(18R-1))]^{-1}>0 .
$$
For fixed $R$ this suffices for the same mass and fine-time tilt argument. A completely bad rectangle fails the majority test. The preceding $N^{-D_*}$ bound therefore covers either history with any retained intermediate component. At the fixed positive endpoint the [positive-vacuum path estimate](terminal_only_ward.md) dispenses with all extra intermediate components.

[Exact arithmetic check](check_retained_bad_cells_ward.py) of the two rates, all four retained-site choices at two primes, and nonzero two-row coefficients at singular fine matrices.

[single]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1dec2f734acd24323f1c1f3977eba4dd7d88e57f/n1/research/stage30_20261124/wilson/exact_blocking.md
