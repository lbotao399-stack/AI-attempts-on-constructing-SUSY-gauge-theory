# A joint finite-window comparison for U16

Import [XuGap.Sprint19RegisteredWindow](../XuGap/Sprint19RegisteredWindow.lean) and use the namespace `XuGap.Sprint19`. The main theorem [weighted_window](../XuGap/Sprint19WeightedWindow.lean) bounds the difference of two signed readings evaluated on a common physical field and a common auxiliary record. Its inputs are **local affine data, bounds for principal inverse columns, a covariance band and envelopes for the complete signed maps**. The proof includes the Gaussian integrals. It requires no estimate of a global inverse difference, independence of masks, or positivity of the signed coefficients.

The marginal comparison, the held comparison and the two versions for unbounded coefficients can also be used separately. All formulas below concern one finite registered list.

## From the original rows to the joint parameters

The source for the rows is *Continuum Yang–Mills Theory*, November manuscript, (10.15) and (10.18)–(10.19), used in *Spin Gaussian*, §2. See [SOURCES.tsv](SOURCES.tsv) for revisions and exact locations. Work at one fixed selection, with one common lift, active projection $\Pi$, oriented frames and real component indexing. For each geometry $s\in\{A,P\}$ let $L_s,f_s$ contain the channel weights in both parts of the selected affine rows. Write

$$
D_s=\Pi L_s^{\mathsf T}L_s\Pi+1-\Pi,\qquad
j_s=\Pi L_s^{\mathsf T}f_s .
$$

The read set $I$ embeds into the active real coordinates. For each $i\in I$ take its own patch $O_i$, containing its center. In the source this includes every color at true midpoint torus distance at most $r/20$ in coarse units. [Windows](../XuGap/Sprint19FiniteColumns.lean) forms $D_{s,i}=D_s[O_i,O_i]$ by summing over **all** selected rows, including boundary crossings. It keeps the identity on inactive coordinates. Extend $v_{s,i}=D_{s,i}^{-1}e_i$ by zero off the patch. The marginal data are

$$
C_s(i,j)=\tfrac12(v_{s,i}(j)+v_{s,j}(i)),\qquad
m_s(i)=-v_{s,i}^{\mathsf T}j_s .
$$

Thus the two ends of a covariance entry may use different inverses. The mean uses the transpose of the original columns. The precision used below is the inverse of this *joint marginal* $C_s$.

Assume both principal matrices invertible. Bound the absolute column sums of the designated A inverse column and every P inverse column by $K$. On patch $i$ bound the maximum absolute column sum of $D_{P,i}-D_{A,i}$ by $\epsilon_i$, the sup norm of the source difference by $\delta_i$ and that of $j_P$ by $S_i$. Put

$$
c_i=K^2\epsilon_i,\qquad h_i=S_i c_i+K\delta_i,\qquad
c=\sum_i c_i^2,\qquad m=\sum_i h_i^2 .
$$

The resolvent identity $D_{A,i}^{-1}-D_{P,i}^{-1}=D_{P,i}^{-1}(D_{P,i}-D_{A,i})D_{A,i}^{-1}$ bounds the column difference in $\ell^1$ by $c_i$. Expanding its pairing with $j_P$ bounds the mean difference by $h_i$. Convexity of the square, injectivity of the read indices and $\ell^2\le\ell^1$ give

$$
\|C_A-C_P\|_F^2\le c,\qquad \|m_A-m_P\|_2^2\le m .
$$

[RowControl.control](../XuGap/Sprint19AffineRows.lean) supplies these inputs directly. Let $L$ bound absolute row sums for P and absolute column sums for both projected arrays, and $d_i$ bound both sums of their difference. On rows with a nonzero projected P coefficient in the patch, bound the offset change by $f_i$ and the P offset by $t_i$. Bound the A offset by $t_i$ wherever the projected coefficient changes. Expanding each product once gives $\epsilon_i=2Ld_i$, $\delta_i=Lf_i+d_i t_i$, $S_i=Lt_i$. These are sufficient tests at fixed projection. Exact agreement in `Windows.Agree.params` only needs offset agreement where a coefficient contributes. Geometric dependencies still include potential arguments even at zero numerical coefficients.

## Physical units and Gaussian integration

The shared variable is the physical **relative coordinate**. Its Gaussian covariance is $C_s/a$ for $a=\operatorname{Re}\beta$. On a common relative coordinate the two innovations differ by $-\sqrt y(m_A-m_P)$. Intertwining of the actual link arguments requires the base fields, orientations and frames as well.
Both sides use the same numerical A trial, with $a=\operatorname{Re}\beta>0$. Write the physical field as $x=m_s+Z/\sqrt y$. The real comparison law of $Z$ has covariance $yC_s/a$, so the physical covariance is $C_s/a$. A physical displacement $d$ enters the standardized comparison with factor

$$
\sqrt{a/y}\,(\sqrt y\,d)=\sqrt a\,d .
$$

For $a\le 2y$, $\sqrt a\,(S_y/\sqrt y)\le\sqrt 2 S_y$ when $S_y\ge0$. These identities are [physical_variance, physical_shift and guarded_price](../XuGap/Sprint19WindowPrice.lean). The complex density ratio and all extracted factors stay in the signed map.

The complete budget scales in the same way. Denote its dependence on the source bounds by $B(a,\delta,S)$. With $\widehat\delta_i=\sqrt y\,\delta_i$ and $\widehat S_i=\sqrt y\,S_i$, [budget_scaled and budget_guarded](../XuGap/Sprint19RegisteredWindow.lean) give

$$
B(a,\delta,S)=B(a/y,\widehat\delta,\widehat S)
\le B(2,\widehat\delta,\widehat S)\qquad (0<a\le 2y).
$$

Here $B$ is defined below. `Roster.guarded_read` applies this bound to the signed integral while retaining both true moments and both disagreement probabilities at $a$.

For $s=A,P$ put $Q_s=C_s^{-1}$, $E_s(x)=(x-m_s)^{\mathsf T}Q_s(x-m_s)$ and $p_{s,a}(x)=e^{-aE_s(x)/2}/Z_s(a)$ with $Z_s$ its Lebesgue integral. Assume $k,u>0$ and $k^{-1}1\le C_s\le u1$ in quadratic form order. [Chart](../XuGap/Sprint19Gaussian.lean) obtains a finite positive mass by product Gaussian domination. Translation by $tC_sv/a$ computes the moment generating function of $v^{\mathsf T}(x-z)$ for every $t$. Differentiation and polarization give the joint second moments, including the shift by $m_s-z$.

Write $p=p_{A,a}$, $q=p_{P,a}$, $\Delta m=m_A-m_P$. Integrating the two log densities cancels their constants in [Chart.joint_entropy](../XuGap/Sprint19JointEntropy.lean). With the matrix pairing taken entrywise,

$$
\begin{aligned}
J&=\int(p-q)(\log p-\log q)\\
 &=\tfrac12\left(\langle Q_P-Q_A,C_A-C_P\rangle
   +a\,\Delta m^{\mathsf T}(Q_A+Q_P)\Delta m\right)\\
 &\le B(a)=k^2c/2+akm .
\end{aligned}
$$

Indeed $Q_P-Q_A=Q_P(C_A-C_P)Q_A$ and each precision is bounded by $k$. The scalar inequality $2(p-q)^2\le(p+q)(p-q)(\log p-\log q)$ now yields `Windows.Control.joint_l1`, namely $\int|p-q|\le\sqrt{B(a)}$. Total variation is half this integral. No perturbative smallness is required.

## One history and one signed sum

The exact equalities are identities of the supplied integrals. In applications require positive inverse coupling, nonsingular original compressions and integrability of the signed maps. The normalized slice fixes only the free reference. Keep the held marginal density, any held phase and the actual conditional law when recombining slices.

[History](../XuGap/Sprint19History.lean) has a common base measure with Lebesgue marginal under `coord`. This permits shared conditional randomness. `History.withTags` gives the product example with one joint auxiliary draw. Densities below are pulled back along this coordinate. Write $J_s(F)=\int p_{s,a} F$ in a real Banach space, including complex coefficient spaces by restriction of scalars.

[Roster](../XuGap/Sprint19SignedRoster.lean) indexes complete ordered occurrences with multiplicity. The same query on a history has one answer in each geometry. A test can require either bit. For acceptance $\chi_j$, raw value $f_j$ and common A extraction $o_j$, the restored summand is

$$
o_j+\chi_j(f_j-o_j)-(1-\chi_j)o_j=\chi_j f_j .
$$

Let $F,G$ denote the two whole restored sums. Let $D$ be the union of disagreements over every listed query, including negative and numerically unused tests. Off $D$, `Roster.signed_difference` identifies $F-G$ with the **signed sum of accepted raw differences**. When projected rows and contributing offsets agree, the answers agree almost everywhere and accepted values match, `Roster.matched_read` gives exact equality of the two integrals.

For measurable $D$, strongly measurable maps up to null sets and finite native second moments, [History.compare_hard](../XuGap/Sprint19HardDecisions.lean) and `Roster.changed_read` prove

$$
\begin{aligned}
\|J_A(F)-J_P(G)\|\ \le{}&
\sqrt{\big[B(a)/2+p(D)+q(D)\big]
       \left(\int p\|F\|^2+\int q\|G\|^2\right)}\\
 &+\int_{D^c}\frac{2pq}{p+q}\|F-G\| .
\end{aligned}
$$

On $D^c$ split $pF-qG$ into $(p-q)(pF+qG)/(p+q)$ and $2pq(F-G)/(p+q)$. Use $\|pF+qG\|^2\le(p+q)(p\|F\|^2+q\|G\|^2)$ and the scalar log inequality. On $D$ use $2t\|pF-qG\|\le p+q+t^2(p\|F\|^2+q\|G\|^2)$ for $t\ge0$. Integrate and optimize in $t$, including zero moments. This avoids any cross moment. `Windows.Control.joint_read` is the version without a disagreement split.

## Holding physical coordinates fixed

For an embedding $e:T\hookrightarrow I$ let $U$ insert free increments and fill the complement with zero. Both sides evaluate at **the same** $s+Ux$ and use the same auxiliary record. In particular each held coordinate equals $s_i$. For either chart, completion of the square in [Slice.normalized_slice](../XuGap/Sprint19HeldSlice.lean) gives, at every $s$,

$$
Q'=U^{\mathsf T}Q U,\qquad C'=(Q')^{-1},\qquad
m'=C'U^{\mathsf T}Q(m-s),\qquad
p'_a(x)=\frac{p_a(s+Ux)}{\int p_a(s+Ut)\,dt}.
$$

Only the positive reference is normalized. `History.conditional_read` proves the resulting integral identity. The band persists on the free chart. [Windows.params_of_compressions and Roster.exact_held](../XuGap/Sprint19RegisteredWindow.lean) give an alternative exact test. It suffices that each principal Gram matrix and its own restricted source agree, even for row spaces of different sizes. If all registered answers and accepted coefficients also agree almost everywhere, the two held readings coincide for every common held value with these properties. Write $r=s+Um'_A-m_A$. Subtracting the two stationary equations gives

$$
Q'_P(m'_A-m'_P)=U^{\mathsf T}[(Q_P-Q_A)r+Q_P(m_A-m_P)] .
$$

The first term retains the effect of the held displacement. The residual satisfies $\|r\|^2\le uk\|s+Ux-m_A\|^2$ for every completion $x$. Restriction contracts the Frobenius norm. Applying the inverse identity on both sides of the restriction and the preceding normal equations yields [Slice.covariance and Slice.drift](../XuGap/Sprint19HeldPrice.lean),

$$
c'=u^4 k^4 c,\qquad
m_\ast=2u^2(k^4c\|r\|^2+k^2m),\qquad
\Gamma(a)=k^2c'/2+ak\,m_\ast.
$$

Here $c'$ and $m_\ast$ bound the squared covariance and mean differences. [Windows.Control.held_read](../XuGap/Sprint19HeldRead.lean) uses the second-moment estimate with $\Gamma(a)$ and the free chart densities. [physical_window](../XuGap/Sprint19PhysicalWindow.lean) also supplies the row estimates and integrates a growth bound $\|F_s\|\le M_s e^{(a-b)E'_s/4}$ for $b>0$. Dilation gives a second moment at most $M_s^2(\sqrt{a/b})^{|T|}$.

## An alternative covering the full integrable quadratic range

The weighted first-moment bound uses both disagreement probabilities at $b$. The second-moment comparison uses them at $a$. Neither step changes the physical trial. Control the dimension factor and the signed change on matched records separately.

Set $0<b\le a$, $d=|T|$, $R=(\sqrt{a/b})^d$, $\gamma=(a-b)/b$ and $w_s=e^{-(a-b)E'_s/2}$. Use the free charts throughout. Suppose the two whole sums are strongly measurable almost everywhere and

$$
w_A\|F\|\le M,\quad w_P\|G\|\le M,\qquad
\min(w_A,w_P)\|F-G\|\le N\quad\text{on }D^c
$$

almost everywhere, with $M,N\ge0$. For growth $e^{\alpha aE'_s}$ take $b=(1-2\alpha)a$ for **any** $0\le\alpha<1/2$. Put $\Lambda=\sqrt{u^2d\,k^4c'}/2$. With $p_b,q_b$ the two positive free densities at $b$, `weighted_window` proves

$$
\|J_A(F)-J_P(G)\|
\le R\left\{M\left[\frac ab\sqrt{\Gamma(b)}+
\gamma\Lambda+p_b(D)+q_b(D)\right]+N\right\}.
$$

The readings on the left use $a$. The probabilities on the right use $b$. The factor $R$ depends explicitly on the dimension. For the unrestricted marginal, [History.weighted_read](../XuGap/Sprint19TiltedHistory.lean) applies with $B(b)$, $c$ and $d=|I|$.

To prove the normalizer bound, recenter the charts and integrate $\log t\le t-1$ against one centered density with $t$ the other density divided by it. The cross-log formula gives

$$
\log Z_A(b)-\log Z_P(b)\le\tfrac12\langle Q'_P-Q'_A,C'_A\rangle .
$$

Exchange the roles and use $\|C'_s\|_F\le u\sqrt d$ and $\|Q'_P-Q'_A\|_F\le k^2\sqrt{c'}$. This proves [Chart.log_mass_bound](../XuGap/Sprint19LogMass.lean) with constant $\Lambda$.

Now $p_a=R p_b w_A$ and $q_a=R q_b w_P$ by dilation. On $D$ charge $RM(p_b+q_b)$. Elsewhere split at the smaller density, then at the smaller damping factor. After division by $R$ this costs at most

$$
M|p_b-q_b|+\min(p_b,q_b)(M|\log w_A-\log w_P|+N).
$$

Use $\log w_s=\gamma(\log p_{s,b}+\log Z_s(b))$ and $\min(p,q)|\log p-\log q|\le|p-q|$. Integration with the joint $L^1$ estimate proves the bound. [Chart.damp_price](../XuGap/Sprint19TiltedPrice.lean) proves the pointwise step. The same dilation proves first-moment integrability for each native reading.

## Diagnostics and scope

* [Scale.nonvanishing](../XuGap/Sprint19ScaleWitness.lean) constructs a literal one-row principal window with $C=1$, offsets $0,-1/\sqrt y$ and $a=y$. By reflection the $L^1$ distance is at least $(1-e^{-1/2})/2$ for every $y>0$. The missing $\sqrt y$ cannot be absorbed into a uniform constant.
* [Correlation.same_single and Correlation.joint_differs](../XuGap/Sprint19JointWitness.lean) use two centered charts with unit diagonal and off-diagonal entries $\pm1/2$. Every single-coordinate integral agrees by reflection. The probability of $x_0x_1>0$ differs strictly for every $a>0$. These examples test the finite Gaussian assertions. No realization by a specific Wilson field is assumed.

Application requires the original common lift with its paths, derivative arguments, orientations, shared frames, instructions, seed and absence tests, active rank, crossing rows, full windows and repair priorities. The support must be fixed before numerical cancellation. `PhysicalMap` in the weighted comparison receives the common field and one tag record. Its raw values must include the actual complex ratio, ordered exterior factors, exceptional terms, restoration and multiplicities at the shared numerical trial. The theorem proves a comparison for the supplied list. It does not construct this physical registration.

The remaining estimates include actual row-change rates and inverse and spectral bounds on the registered sectors, the signed envelopes or moments, disagreement probabilities and the retained numerical change. Different auxiliary kernels, different held distributions, changed active spaces and unmatched records require separate comparisons. The finite result supplies no uniform connected or rooted sum, long-support tail, or passage through the original interacting normalization and ordered limits. The upstream U03, U04, U10 and U15 inputs remain external.

See also the [comparison including the phase](../Gaussian/README.md).
