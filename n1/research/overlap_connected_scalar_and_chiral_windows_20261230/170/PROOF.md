# A connected ultraviolet scalar tail on one fitted history

## 1. The comparison

All named sources refer to the line ranges in [SOURCES.tsv](SOURCES.tsv). Assume the original adjoint-overlap construction and the analytic estimates identified in [the source review](AUDIT.md). Use the all-antiperiodic spin character, a common compact physical box, a single finite auxiliary history of depth $N$, and the pre-inverted current and bilinear labels of Inverse §3. Fix their reference coordinates in a bounded set. Let $d=3^i$, $m=n_0$, $L=3^{k_0}$, $a_s=1/(mL^s)$. Each of the four periodic coordinates has $dmL^s$ sites. Choose the fixed cover reserves, then $L$ sufficiently large, then the remaining delays of Components and Tests. Constants below may depend on the fixed choices, including $m,L$ and the box.

Give a finite ordered list of labels weights $\omega_i>0$ with $\sum_i\omega_i\le1$. Omit zero weights. For unit physical $C^4$ profiles and small $r>0$ use
$$
 \|u\|_*=\sum_{I\ne\varnothing} |u_I|\,\pi_I,\qquad
 \pi_I=\prod_{i\in I}(r\omega_i/8).
$$
On positive degrees this is a norm. Use the actual finite exponential prescription of Scalar (6), including every collision correction. Write $u_s$ and $v_s$ for degrees two and at least three of the evaluated $W_s-W_s^{\rm loc}$. There is no degree one left. Put
$$
 Y=\sum_{s\in[t,N)} (u_s+v_s),\qquad
 \mathcal D=\sum_{s\in[t,N)}(\|u_s\|_*+\|v_s\|_*).
$$
Use $M$ for the integrated numerator with exactly these scalar remainders removed, $Z=M_\varnothing\ne0$, $F=M/Z$. Thus the original reading is $e^Y F$. Both readings retain the same source-free parameters, exceptional packing, auxiliary histories, other scalar terms, remaining numerator and integrated divisor. The comparison is internal to this fixed cutoff. We prove
$$
 \log(e^YF)-\log F=Y,\qquad
 \|Y\|_*\le\mathcal D\le
 C_* j^2\frac{(2/L)^t}{1-2/L},\qquad j=C_Jr.                       \tag{1}
$$
The interval may be empty. $C_*$ is independent of $N,d,t,r$ and the size of the list under the common analytic hypotheses. The connected change has no extensive multiplier. The estimate concerns the indicated scalar deletion alone.

## 2. A second estimate on the quadratic sector

For each root, sum the absolute entry costs over monomials with their label weights and cover weight $e^{2n}$, then take the supremum in the root. The entry cost is a supremum over local profile values *after* collecting the original positions in that entry. It retains the six regular gauge derivative orders and exceptional values of Components. Keep the same lifted signs, common balls, attachment sets and prescribed readings. In degrees one and two only, use constant label radii $r\omega_i$ and local tests of modulus at most one and Lipschitz constant at most $1/\sigma_s$, where
$$
  \sigma_s=(1+s)^2L^{-s}.
$$
We justify this change directly, since the original norm with $\rho_s=L^{-9s/10}$ alone does not give a uniform comparison in the needed direction.

1. Tests 80–91 gives $b_s a_s\le C\sigma_s$ with $b_s=b(x_s)$, using $b_s\le Cb_0(1+s)^2$ and bounded $b_0/m$. Also $\sigma_{s+1}\le4\sigma_s/L$ and $a_s/\sigma_s\le1/m\le1/L$. Thus $\sigma_s\le1$ and a test at the output restricts contractively to the child. Constants here can be fixed before $L$ by taking the prescribed mesh and coupling delays.
2. On each short child choose the same central finest descendant of its root for all short terms at that root. It is available in the root cell. Subtract the profile value there in the common lift. The sup cost is at most $C(1+n)b_{s+1}a_{s+1}/\sigma_s\le C'(1+n)/L$. The child Lipschitz cost is at most $4/L$. Across separated signed translates the sup bound pays the additional seminorm since the separation is at least $1/2$. Telescope products of two tests, keeping one difference in each term. One spare input cover exponent pays $1+n$. The constant part of the short regular sum has exactly the prescribed constant reading, which vanishes on the complement. Linear (1) gives $C L^{-w-1}$ there and $C L^{-w}$ on differences before their extra $1/L$. Long entries in this step use the *input cover threshold* of Linear 117–121. Exceptional and missing-mask terms pay absolute bounds before cancellation, as in Linear 87–146 and Tests 137–169. This yields $C L^{-w-1}$ for a single complementary input root. General input still costs $C L^{-w}$ by restriction and the common majorants of Tests 111–135.
3. The actual numerical matrix $M_s$ averages all $L^4$ offsets, with the same placements in the lifted frames. The error in $L^w M_s-H_\tau$ is at most $1/4$ by Inverse 105–117. For the even block $H_\tau=1$. For the odd block it equals $t_s/t_{s+1}$, with $t_s=\exp((\log\log x_s)^2)/\sqrt{x_s}$ and $x_s=x+s\ell$. Since $2y(\log\tau)'(y)=-1+4\log\log y/\log y<0$ after the delay, this ratio is at least one. The reverse triangle inequality now gives $\|M_s^{-1}\|\le(4/3)L^w$ in both blocks. This uses the actual derivative units, independent of the bare coupling normalization.
4. For the diagonal column, expanding about a common point in the parent cell costs $C(a_s/\sigma_s+\sigma_{s+1}/\sigma_s)\le C'/L$ per difference on a child. The constant term is the original numerical column. The average and inverse in Tests (4) leave a multiplier at most $(4/3)C''/L$ on the preceding column bound. The raw start uses values, including the compulsory flag payment of Insertions 192–227. Hence the diagonal column has norm at most a uniform $D$ and constant reading equal to the identity. Its two arguments at birth are at the very same finest site.
5. The nonlinear input needed here is only the homogeneous two-occurrence term in Connected (3). In the proof at 151–274 a tested output tuple restricts to each incident input. Distinct labels give the product bound, repeated labels vanish. The independent overcount follows the slot matching and compulsory flag payments. The hit polynomial, derivative estimates, packing corrections and kernel integrations use only these entry bounds. No gauge derivative acts on a profile. This repeats the homogeneous estimate at the new test lengths with a loss $p_s\le C_{L,h}(1+b_{s+1}+S_{x_{s+1}})^C$. In particular $\log(1+p_s)=o(s)$ with the fixed data. Higher degrees will use only the original tests.

The two estimates act on identical arrays. None of the profile norms, auxiliary radii or bounds above occur in the fit, numerical matrix, signed subtractions or choice of microscopic points.

## 3. The two passes and their costs

Use $\mathcal T_s$ for the nonscalar linear step summed over all children and $\mathcal U_s$ for its scalar. Write $P_s$ for the even constant reading, zero on a mixed pair, $D_s$ for the diagonal, and $A_s$ for the full preimage operation on numerical coordinates. At every child of $o$ it places $L^{-4}M_s^{-1}y^o$ in the even frame. By Tests (4)–(5),
$$
 P_sD_s=1,\qquad \mathcal T_sD_{s+1}A_s=D_s .
$$
The order in the second identity acts first on the numerical coordinate. In particular, $\|A_s\|\le4/(3L)$. This bound uses the supremum over output roots of the preimage operation. There is no extra count of children here.

Let $n_s,c_s$ denote the nonscalar and scalar quadratic births, each bounded by $p_s J_{s+1}^2$, where $J_s$ is the linear cost. Solve
$$
 X_s=\mathcal T_s Q_{s+1}+n_s,\quad z_s=P_sX_s,\quad Q_s=X_s-D_s z_s,\quad Q_N=z_N=0,
$$
then $v_0^{\rm pair}=0$, $v_{s+1}^{\rm pair}=A_s(v_s^{\rm pair}-z_s)$. In this section write $v_s^{\rm pair}=y_s$ to distinguish the lift from the physical higher-degree remainder. Start the actual pair at $H_N=D_N y_N$ and integrate $H_s=\mathcal T_s H_{s+1}+n_s$. Substitution and descending induction give
$$
 P_s Q_s=0,\quad H_s=Q_s+D_s y_s,\qquad
 W_{s,2}=\mathcal U_s Q_{s+1}+\mathcal U_sD_{s+1}y_{s+1}+c_s.           \tag{2}
$$
The signed insertion is necessary even when the final retained pair reading is zero. The middle scalar in (2) is part of the perturbation. The four results in [SignedPair](../XuGap/Sprint170SignedPair.lean) prove this calculation and derive the scalar cost recursion from the operator estimates.

Set $\lambda=17/(9L)$, let $R$ bound $P_s$, and put $K=1+DR+R$. Choose $P$ large enough that $Kp_s(16/17)^s\le P$ at every level. Linear insertion at a root has coefficient $a_s^4 D_s M_{s-1}^{-1}\cdots M_0^{-1}v_0$. The worst one-step multiplier in its uniform envelope is $(4/3)L^{-1/2}$ at $w=7/2$. Thus $J_s^2\le x_s^{\rm lin}=j^2(16/(9L))^s$, where $C_J$ includes the initial volume, orientation and column bounds. This is a recurrence on the envelope, with no claim that the measured norms themselves have consecutive ratios bounded in this way. Consequently
$$
 Kp_sJ_{s+1}^2\le Pj^2\lambda^s .
$$
The backward transfer on the kernel costs $a\le C\sqrt L$. The even price includes $L^4 L^{-3-1}$ and the mixed price $L^4 L^{-7/2}$. Increase $L$ to make $Ka\lambda\le1/2$. From (2) and the definitions,
$$
 \|Q_s\|+\|z_s\|\le Ka\|Q_{s+1}\|+Pj^2\lambda^s
 \le 2Pj^2\lambda^s.
$$
The second inequality follows backwards from zero. The forward ratio is $(4/(3L))/\lambda=12/17$, so
$$
 \|y_s\|\le (12/5)\,2Pj^2\lambda^s
$$
by induction from zero, using $(12/17)(1+12/5)=12/5$. The unrestricted scalar multiplier $\|\mathcal U_s\|\le bL$ is used once. This gives
$$
 \|W_{s,2}\|\le A_2 j^2\lambda^s,\qquad
 A_2=P\,[1+2b(17/9)(1+12D/5)].                                     \tag{3}
$$
These inductions are [Quadratic](../XuGap/Sprint170Quadratic.lean), ending in `PairPass.scalar`.

## 4. Higher degrees on the original chain

Return to $\rho_s=L^{-9s/10}$ and the auxiliary radii $r\omega_i L^{\alpha s}$ with $\epsilon=1/100,\ \alpha=1/2-2\epsilon,\ q=L^{-\epsilon}$. Enlarge $P,D,C_J$ jointly for the two estimates. For the original tests take $L^\epsilon\ge2$, so the worst linear cost is $jq^s$. The even and odd transfer factors on the descending pair are bounded by fixed multiples of $L^{-43/50}$ and $L^{-23/50}$. The ascending lift factor is at most $q^3\le q/2$ for large $L$. At degrees at least three the full linear multiplier is at most $C L^{1-3\alpha}=C L^{-11/25}$. Both descending multipliers can be made at most $1/2$. Absorb constants in the step loss with $p_s q^s\le P$. Choose $r$ so that
$$
 2Pj\le1/2,\qquad [2(1+D)+8]Pj^2\le j .
$$
This supplies the original Sprint103.Chain hypotheses. Its two pair inductions give the full pair bound $(1+D)2Pj^2q^s$. If the total next cost is at most $2jq^{s+1}$, the nonlinear map is in its domain and costs at most $4Pj^2q^s$. Starting at zero higher input, the remainder is at most $8Pj^2q^s$, closing the bound on the total. For scalar extraction use $\beta\ge C L^{1-2\alpha}$ once. Here $\beta$ denotes an estimate constant, separate from the fitted couplings. Sprint103.Chain.scalar gives the whole degree at least two rooted bill
$$
 W_s^{\rm hi}\le A_3 j^2 q^s,\qquad A_3=P\,[\beta(2(1+D)+8)+4].
$$
Use this upper bound only to pay the entries of degree at least three. The argument includes nonlinear interactions of the actual pair. Discarding that pair from the input would not justify this estimate.

## 5. The local evaluation and the order of sums

For a root at level $s$ and cover $n$, write $\ell_s=\sigma_s$ or $\rho_s$ according to the sector. In either case $b_s a_s\le C\ell_s$. Center the Taylor subtraction at Scalar's fixed microscopic descendant. If $D_X=C_0(1+n)b_s a_s<d/8$, lift there. A term of positive order $i$ or the first remainder after order $i-1$ costs at most
$$
 C_i(D_X^i+\ell_sD_X^{i-1})\le C_i'(1+n)^i\ell_s^i,\qquad 1\le i\le4.
$$
Use the ordinary Taylor bound on the value and the order $i-1$ bound on its first differential, with the Lipschitz bound alone at $i=1$. Signed translates are separated by at least $3d/4$. Sequentially expand in source order, stopping at the first remainder. The unstopped branches are exactly the subtractions of total order at most three. The others pay order four and there are at most $\binom{k+3}4$ at label degree $k$. If $D_X\ge d/8$ the subtraction is zero and $1\le C(1+n)^4\ell_s^4$ directly. This physical diameter test differs from the linear cover threshold in §2.

Let $c(o,n)$ be the rooted cost at cover $n$ without $e^{2n}$ in each sector. For the quadratic sector one can assemble the local estimate from five terms. At a fixed root and cover let $W$ take the two ordered test slots, with the output vector already weighted. Use the maximum norm on the input label tuples, evaluating only the first and second labels of each ordered pair in their respective slots. The operator cost is bounded by $c(o,n)$ by the entrywise definition. Write $p_i,q_i$ for the two Taylor lists. With $x,y$ the original tuples, bilinearity gives
$$
 W(x,y)-\sum_{i<4}\sum_{j<4-i} W(p_i,q_j)
 = W\big(x-\sum_{i<4}p_i,y\big)
   +\sum_{i<4} W\big(p_i,y-\sum_{j<4-i}q_j\big).
$$
Use $\delta=H(1+n)\sigma_s$ with $H$ large enough that $\delta\ge1$ on long entries. If $K_0$ bounds the individual test constants above, each term costs at most $c(o,n)K_0^2\delta^4$. On a long entry use $W(x,y)$ directly. The short or long choice is common at a fixed root and cover since the radius test uses the prescribed upper diameter. [TaylorPair](../XuGap/Sprint170TaylorPair.lean) proves the identity and supplies the localized vector estimate with $T=5K_0^2H^4$. The test spaces may be taken as products over the entries with the maximum norm, restricting the profiles to their respective cells. All maps use the same original positions within each entry. One can increase $K_0$ to use a common $T$ for both sectors.

The radius reduction by four pays the signed constant and untouched arguments. The remaining $2^{-k}$ absorbs $(1+k)^4$ uniformly. For the higher sector we keep $L^{-3\alpha s}$ from $k\ge3$. With one common $T$, the evaluated vector $v(o,n)$ satisfies
$$
 \|v(o,n)\|_*\le T(1+n)^4 f_s c(o,n),\qquad
 f_s=\begin{cases}\sigma_s^4& k=2,\\
 \rho_s^4 L^{-3\alpha s}& k\ge3 .
 \end{cases}
$$
The rooted weighted sum is bounded by the corresponding actual $W$ before (3) or its higher-degree counterpart. A nonzero evaluated vector requires either a microscopic argument or the local center near the box. Enclose the box in $[-B,B]^4$ and take $C$ an integer bounding the physical margin divided by $1+n$. Sprint22.Near then holds on the lifted coordinates. This inference concerns the evaluated fee alone.

At each cover count roots first. Sprint22.box_card gives at most $(2(B+C)+1)^4(mL^s)^4(1+n)^4$ even for wraps. Unweight the rooted estimate by $e^{-2n}$ and sum, using $(1+n)^8 e^{-2n}\le8^8e^{-n}$. Thus the vector sum has norm at most
$$
 S(L^s)^4 f_s W,\qquad S=(2(B+C)+1)^4\,m^4 T\,8^8/(1-e^{-1}).
$$
Absolute summability follows by the same bound. [Localization](../XuGap/Sprint170Localization.lean) uses the vector assembly and Sprint22.Layer directly. No factor $d^4$ occurs.

For degree two the mesh cancels $\sigma_s^4$ except for $(1+s)^8$. The reserve is explicit. Induction gives $150+s\le150(1+1/150)^s$, and $(151/150)^8(17/18)<1$. Hence $(1+s)^8\lambda^s\le150^8(2/L)^s$. In higher degrees the mesh, fourth order, radius payment and $q^s$ give $L^{-(21/20)s}$ by Sprint103.balance. This is at most $(2/L)^s$. Summing the common geometric majorant proves (1) with
$$
 C_*=S\,(150^8 A_2+A_3).
$$
This explicit constant is deliberately coarse. None of these estimates gives a uniform endpoint $L^{-t}$.


## 6. Connected extraction and ordinary perturbation

Integrate with every saturated stratum retained. The comparison scalar is numerical, even and has no constant term. In particular it can be removed after integration, and the integrated body is unchanged. Work in the commutative total-even part of the ordered source algebra over $\mathbb C$. Collect all entries at a fixed scale and monomial, then write the resulting terms as $w_i$. Each has $w_i^2=0$. Distinct monomials may overlap, and the same monomial may occur at different scales. Commutativity and nilpotence give
$$
 e^Y=\prod_i(1+w_i),\qquad e^{-Y}=\prod_i(1-w_i).
$$
Both products retain all allowed cross terms. In the reporting convention of Birth 62–72 the sign $(-1)^{b(b-1)/2}$ for $b$ odd labels is applied once to the whole coefficient. Its product defect $(-1)^{bb'}$ equals one on scalar monomials, since each has even odd-label count. Equivalently apply this norm-preserving sign only in the final reading.

Choose a truncation index $h_0$ strictly greater than the number of labels. For either unit $U=F,e^Y F$, $(1-U)^{h_0}=0$, and
$$
 \log_{h_0} U=-\sum_{k=0}^{h_0-1}\frac{(1-U)^{k+1}}{k+1}.
$$
For the degree derivation $E$, the finite product rule gives $E\log_{h_0} U=(EU)\sum_{k<h_0}(1-U)^k=(EU)U^{-1}$. Sprint103.quotient_inverse supplies that inverse. In Sprint103.same_vacuum take $z=Z^{-1}$ and $Q=z\sum_{k<h_0}(1-Mz)^k$. Both $Zz=1$ and $MQ=1$ now hold. Since $Ew_i=(\deg w_i)w_i$, the difference of the two logarithmic derivatives is $\sum_i Ew_i$. Recover the positive degrees by dividing each by its degree. Both logarithms have zero body, so this proves the full equality in (1). The code uses additive maps for the positive-degree reading and its degree-divided version. The relation between them is required on every input to the derivation. Taking the reported vector with its weighted sum norm gives (1) through [ConnectedScalar](../XuGap/Sprint170ConnectedScalar.lean).

In particular, for a nonempty ordered set $I$ the individual coefficient change is at most $\mathcal D/\pi_I$. Restricting to the $k$ extracted labels by sublist consistency and taking each weight $1/k$, the price is $(8k/r)^k$. There is no extra factorial for distinct ordered labels. A repeated even direction can be represented by distinct copies before reading. A different convention for derivatives on a single commuting variable must include its own multiplicity. Zero weights give no such extraction.

For an ordinary normalized reading $P$ on an extended list, retain all spectator and measured data and multiply by $e^{-Y}$ using only its physical labels. At fixed tested list, the norm of one monomial action is at most its weighted modulus times the variation norm of $P$. Indeed the allowed labels are disjoint and the coefficient signs have modulus one. The sum of monomial costs **within each scale** equals the weighted norm there by the collection rule. The sum over all scales is at most $\mathcal D$. Inducting on the finite product and using $1+x\le e^x$ proves
$$
 \|(e^{-Y}-1)P\|\le (e^{\mathcal D}-1)\|P\|.
$$
[Perturbation](../XuGap/Sprint170Perturbation.lean) proves this under the single-monomial action bound. The loss is distinct from the connected estimate. Under APContinuation (1)–(2) the same numerical operation commutes with the fresh measured pullback, noise exponential and joint pushforward. Use the signed mean and shared cross corrections of that rule. Sublist consistency holds because each physical scalar coefficient uses only its own labels. Take the supremum after testing the full allowed list and, if needed, reduce the physical radius to fit both estimates. The resulting cost is at most $C_{\mathcal B,s,R,R_g}(e^{\mathcal D_{\max}}-1)$ at every allowed stop, with $\mathcal D_{\max}$ the right side of (1). The constant is used once. This assertion uses the extra original continuation theorem with its class and period delays. It takes no logarithm of a measure.
