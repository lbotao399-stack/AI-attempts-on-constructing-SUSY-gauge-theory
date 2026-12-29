# U03 · The full child sum and delayed χ reads

The entry point is [Sprint02SameHistory.lean](../XuGap/Sprint02SameHistory.lean). It imports the complete development. The result concerns the uniform centered mass mark paired with the odd discrepancy Δ on the original fixed-ratio trajectory. The leading **completed stationary reference** cancels at the first read and at every reference age. For the actual arrays we prove a finite error bound and a sufficient limit criterion. The uniform physical comparison needed to apply them is open.

[Source pins and line ranges](SOURCES.tsv) use public revision `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. In the following, *Connected*, *Linear*, *Inverse*, *Tests* and *Insertions* denote the corresponding `overlap_division_*` sources. *Super* denotes `overlap_supercurrent_separated_dec25.md`.

## The first read

Choose the first incident marked anchor as in Connected lines 50–59 and keep Δ first. Use the lifted constant profile throughout the Taylor read. At a parent the sum of input roots has **unit weight at all $L^4$ children**. Inverse (1) averages columns in defining its basis, so the forward matrix in the unaveraged recursion is $R=L^4 M$. The odd source and its reading carry the same lifted spin transition. This uses neither a thermal zero mode nor a new choice of physical spin structure. See Inverse lines 38–81 and Insertions lines 118–171.

Write $u$ for the emitting child in $D_L=(\mathbb Z/L)^4$, $r_i\in\mathbb Z^4$ for a displacement with occurrence label $i$, and $a=u+[r_i]$ for the landing residue. For an arbitrary representative section $s$, retain the integer carry $c$ given by
$$
 s(u)+r_i=s(a)+Lc.
$$
[FullChild](../XuGap/Sprint02FullChild.lean) proves this identity coordinatewise and reindexes the absolutely convergent occurrence sum by a permutation. In particular [Sublattice](../XuGap/Sprint02Sublattice.lean) proves
$$
 \sum_{u,i}K_{u+[r_i]}d(u,i)
 =\sum_a K_a\left(\sum_i d(a-[r_i],i)\right).
$$
The operators may vary arbitrarily with the residue. Vanishing for **every** family of bounded real-linear operators is equivalent to zero of each inner column, by testing the identity on a single residue. For a particular kernel this condition is sufficient. No input covariance is needed for the equivalence. For example the involution $(u,r)\mapsto(u+2[r],-r)$ suffices when its two coefficients are opposite. For a weighted centered pair the exact defect is $w(a-[r])-w(a+[r])$. The theorem `masked_pair` gives a read of one when a mask keeps just one emitting child and the two landing residues differ.

The physical specialization uses the following source facts. Stationary, Rotation, Curvature, Determinant, Regions, Inherited and Components refer to the corresponding files in the occupied-overlap series listed in the source table.

* Linear lines 289–301 give the leading constant-curl multiplier $L^{-2}t'/t$. Stationary lines 103–116 and 174–180 explain the tree gradients. [StationaryDelta](../XuGap/Sprint02StationaryDelta.lean) evaluates the discrete curl of $A(x,e)+c(e)+\psi(x+e)-\psi(x)$ with $A$ additive in $x$. Both $c$ and $\psi$ can change with every child, send and displacement. The result $A(a,b)-A(b,a)$ is independent of them. This covers arbitrary such tree representatives. A genuinely varying curl requires the column test or an explicit error bound.
* Insertions lines 20–35 give the clover differential. In Super (7), (9) and lines 345–351 the opposite-chirality flat overlap symbol is odd. Fourier inversion on the completed cover gives $d(-r)=-d(r)$ by the change $p\mapsto-p$. The grouped localization in Rotation lines 101–143 supplies the relevant absolute sums. The centered $O_1,O_2$ shifts are odd, the $O_3$ difference and each oriented linear force difference on constant curl vanish, and the derivative-profile columns vanish at profile one. Thus each leading component of the matched discrepancy has zero total before any spin projection. The source identification of the flat symbol and the exact leading curl is analytic input. Lean proves the stencil, gradient and summation deductions from these data.
* The centered mass mark has two ordered legs. In the frozen connected one-slot output a cross contraction leaves one leg open. With no cross the product is disconnected, and a self-pair cannot produce a charge-two scalar. Use the actual ordered pair rules and contact reductions of Determinant lines 127–152 and Regions lines 84–118. For each send, summing the unrestricted mass anchor is equivalently summing its displacement from the landing slot. This step uses the **uniform** mark. [SignedJoin](../XuGap/Sprint02SignedJoin.lean) composes the cross, possibly nonlocal mass and open end in that order, changing residue after each fine displacement. Signs and contact choices can be kept as separate labels. The norm proof embeds compatible routes into the product of the three kernel rosters. The cell convolution of Curvature lines 95–118 suffices. No permutation of noncommuting spin factors occurs.

These facts prove the reference first read via `stationary_first` and `cross_read`. The conclusion concerns the signed leading one-slot component after common-frame completion. The nonlinear force, collar, cubic and contact corrections of Super, a nonconstant mass profile and changes of the physical source normalization are separate contributions.

## Reference propagation and the cut

Fix one common lifted frame on the completed reference list. After the uniform sum over the mass anchor, the cross, ordered mass and open-end route acts on a displacement coefficient only through the landing residue and the route label. Explicitly its operator is
$$
 U_{a+[z+h],v}\,H_{a+[z],k}\,C_{a,i},
 \qquad z=C.{\rm off}(a,i),\quad h=H.{\rm off}(a+[z],k).
$$
The symbols on the right are composed in the displayed order. By the section identity, the two carries for $r$ and then $z+h$ add to the carry for $r+z+h$. This follows by adding the two integer identities and cancelling the middle representative. The final coarse offset is then added once. For the two successive cells the fine representatives $s_1(u)+L s_2(v)$ cover $(\mathbb Z/L^2)^4$ exactly once, by reduction modulo $L$ and then division by $L$. This uses a common parent alignment and the full roster of descendants. Only the completed free coefficients use this cell period. Fine translations of the stationary potential need not be symmetries.

Here is the two-level check. Write $u,v$ for successive emitting children, $a=u+[r_i]$, $r'=c_1(u,r_i)+o_1(a,\alpha)$, and $b=v+[r']$. For fixed $i,\alpha,\beta$ first recover $u=a-[r_i]$, then $r'$, then $v=b-[r']$. Thus the change $(u,v)\mapsto(a,b)$ is triangular and bijective. The sum is
$$
 \sum_{b,\beta}K^2_{b,\beta}
 \left(\sum_{a,\alpha}K^1_{a,\alpha}\left(\sum_i d_i\right)\right).
$$
Here a second-layer operator must be the same for all incoming occurrences with the same landing residue and route label. The product of the two summed operator norms and the input absolute sum bounds the entire series. With child-dependent input $d(u,i)$, replace the innermost sum by $\sum_i d(a-[r_i],i)$. Its vanishing for every $a$ suffices. Necessity holds for the universal one-level test by selecting the identity at a single residue. For a fixed kernel further cancellations are possible. At depth two the mixed total has the two contributions from transporting the first join and joining the transported singleton. The same proof applies separately to each. Induction from the odd singleton and empty mixed row gives zero totals at every reference age. All occurrences, including their carries, remain in the next row.

**Boundary test.** In one coordinate take $L=3$, representatives $0,1,2$, $d(1)=1,d(-1)=-1$, first operator the identity and offset zero. The first total vanishes, but the carries $1$ and $-1$ have coefficients $1,-1$. A second operator allowed to inspect its emitter $v$ as well as its landing $b$ can test $b=v+1\bmod 3$. Summing over all three emitters returns 3. The other coordinates may be spectators. Such an operator lies outside the stated kernel class. Any dependence of this kind must be separately estimated.

For each age the coefficients of a row are indexed by occurrences. A push uses the old displacement to select the landing residue and adds the carry to the outgoing displacement. Its total equals the sum of the kernel operators applied to the old total. Starting from $(G_0,K_0)=(\Delta_{\rm lin},0)$, propagate $G$ linearly and $K$ by its linear push plus a joined push of $G$. Since both incoming totals vanish, both outgoing totals vanish. The proof `all_reference_ages` permits a new nonlocal mass shape at every step. It only asserts this for the specified reference push and retains the full occurrence rows.

[OffsetWeight](../XuGap/Sprint02OffsetWeight.lean) proves $|c_k|\le |r_k|$ for every translated box, including centered boxes and negative displacements. With $q\ge1$ the weight $q^{|r|_1}$ therefore propagates at one fixed rate. [UniformOffset](../XuGap/Sprint02UniformOffset.lean) bounds the weighted join by the product of the three weighted sizes. If the two linear sizes are at most $c\ge1$ and the joined size at age $i$ is at most $c^{i+1}$, the initial size $A_0$ yields sizes at most $A_0 c^j$ and $A_0(2c^2)^j$. An omitted roster supported at distance at least $R$ has absolute sum at most the weighted size divided by $q^R$. This controls slot displacement. A short slot can still have a long guard, curvature path or winding record.

For any subset of occurrences, [MaskedWindow](../XuGap/Sprint02MaskedWindow.lean) charges the realized short-read mismatch plus the norm of the reading times the omitted absolute sum. This implements the negative tail in Linear lines 239–259. The numerical identity alone cannot justify erasing a flagged or masked term.

## Actual regeneration

Let $n=N-s$. Use the same maps $P_n U_n=1$, $A_n U_n=U_{n+1}R_n$ with $A_n$ the full child sum. Denote the ordered product of left inverses by $B_0=1$, $B_{n+1}=B_n R_n^{-1}$. Write
$$
 X_0=0,\quad X_{n+1}=A_n X_n+J_n,\quad Q_n=1-U_nP_n,
 \quad w_n=B_nP_n X_n .
$$
[Regeneration](../XuGap/Sprint02Regeneration.lean) proves
$$
 w_{n+1}-w_n=B_{n+1}P_{n+1}(A_n Q_n X_n+J_n).
$$
The two terms include the regenerated reading and the direct birth. In particular the entire signed prefix through age $j$ is just $w_j$. No absolute sum over earlier approximation errors is necessary.

Suppose both the inverse norm and the combined outgoing read and complement bound on a zero-read input are at most $b\le1$. Let the combined direct birth bound be $A a^n$. Set $q_n=b^n\|Q_n X_n\|$. The exact recursion gives
$$
 \|w_{n+1}-w_n\|+q_{n+1}\le b^2 q_n+bA(ba)^n.
$$
For $b^2<r<1$, $ba\le r$, choose $M=A\max\{b/(r-b^2),b/(1-r)\}$. [Window](../XuGap/Sprint02Window.lean) proves $q_j\le Mr^j$ and
$$
 \|w_N-w_j\|+q_N+Mr^N\le q_j+Mr^j.
$$
Thus the whole remaining error is at most $2Mr^j$, including delayed reads from all earlier births. For the fixed large ratio in Super (15), Connected (2)–(3) and Inverse (2),(4), the intended estimates after absorbing fixed losses are $a=L^{-1/2+2\eta}$, $b=L^{-1/2+\nu}$, $A=O(p)$. The two exponents correspond to $ba=L^{-1+2\eta+\nu}$ and $b^2=L^{-1+2\nu}$. These estimates must hold on the same profile-aware arrays.

## What a physical application must supply

1. Register the original frame, first mark, full child matrices and normalized projection on a common actual history. Supply the bounds above through age $N$, including exceptional values, all subsequent slot sectors and the original support norm.
2. On one admitted prefix $0\le n\le W\le N$ supply [Comparison](../XuGap/Sprint02Comparison.lean) lines 17–44. The linear bounds use fixed $d\ge1$, the mixed join uses $p\ge1$, and the local single and mixed defects have bounds $\epsilon d^n$ and $\epsilon(d^2)^n$. The initial singleton error is at most $\epsilon$. The two specified singleton growth bounds are $d^n$. This requires uniform completion on the actual joined query lists, including the six normalized derivatives, changes of hull, wave and graph terms, profile variation, small vertices and compulsory flags.
3. [EvenSlice](../XuGap/Sprint02EvenSlice.lean) removes the odd linear noise on one common symmetric marginal with an even frozen kernel. For actual kernel $K$, frozen kernel $K_0$, deterministic vector $v$, odd noise $Z_1$ and remainder $R$, the error is bounded by the integral of
   $$
   \|K-K_0\|(\|v\|+\|Z_1\|)+\|K\|\|R\|.
   $$
   This needs the actual chart split, integrability and bounds on the displayed terms. Inherited lines 47–69 treat a singleton. Extending its registration and differentiated estimates to all generated two-mark arrays remains a physical input. A pure $1/S_y$ term can be too large since $p$ may contain a positive power of $S_y$.
4. For every candidate cut on the same history, bound the mismatch to the retained short sum plus $B$ times the omitted absolute sum by $p\epsilon(4d^2)^j$. This is sufficient by the triangle inequality. Alternatively, at one specified cut use an independently proved signed discrepancy $\tau$ against the full reference total. Then
$$
 \|w_N\|\le b^j\{B p\epsilon(4d^2)^j+\tau\}+2Mr^j .
$$
The converse fails even for the two real occurrences $1,-1$ with both omitted, zero comparison value and identity read. The signed discrepancy is zero and the absolute omission costs two. For a moving cut one needs the stated family of bounds, or a bound proved directly at the chosen moving index. The zero reference total alone supplies no estimate of the comparison value.

The singleton error is at most $\epsilon(2d)^j$, and the mixed error at most $p\epsilon D^j$. Bilinearity introduces $p$ once. With $M=kp$, `same_history` gives for every cut of that single history
$$
 \|w_N\|\le (B+1)p\epsilon D^j+2kp r^j.
$$
Fix an integer $m$ with $Dr^m\le1$. For $0<\delta<1$, $p r^W\le\delta$ and $D\epsilon p^{m+1}\le\delta^{m+1}$, `one_tolerance` gives $\|w_N\|\le(B+1+2k)\delta$. [MovingCut](../XuGap/Sprint02MovingCut.lean) takes the first age with $p r^j\le\delta$ and proves convergence given $p r^W\to0$ and $\epsilon p^{m+1}\to0$ with fixed constants. For the subpower $p$ of Components lines 15–36 a positive power of $g$ times a fixed polynomial in the stated parameters suffices for the second condition. The admitted physical prefix and the first condition still have to be established together.

**Review proof.** FullChild 35–48,61–109,145–168, Sublattice 24–65 and SignedJoin 17–35,49–76 justify the two reindexings. For translated boxes each coordinate satisfies $L|c|\le |r|+L-1$, so integrality gives $|c|\le |r|$. The weighted claim in UniformOffset 77–84 needs finite weighted input and operator sums at the chosen $q$, including the bound $c^{i+1}$ on the join. A choice $q=1$ gives no distance decay. A long guard can occur at zero slot displacement. MaskedWindow 16–28 supplies the discrepancy needed by Readback 20–35 with the displayed sum of costs. In SameHistory 45–65 the separate cost hypothesis relates $P_j y_j$ to the reference row. It is not inferred from Comparison. For $D=4d^2$, take the least $j\le W$ with $pr^j\le\delta<1$. Then $j\ge1$ and
$$
 \delta^m p\epsilon D^j\le D\epsilon p^{m+1}(Dr^m)^{j-1}\le\delta^{m+1}.
$$
This proves the tolerance claim including $r=0$. For convergence the constants must be fixed along the admitted family and both smallness conditions must hold there. Components 15–36 handles fixed polynomial losses against a positive power of $g$. It supplies neither the admitted prefix nor the two-mark comparison on it.

This leaves the physical uniform comparison, the separate opposite-charge and fitted/profile corrections, and the full tuned normalized flow open. No score or unconditional mass response follows.
