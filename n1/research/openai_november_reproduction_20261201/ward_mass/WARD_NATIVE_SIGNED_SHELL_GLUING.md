# Exterior shell gluing of the two native Ward signs

Keep the original heavy endpoint mass, \(\beta=4\log N\), physical AP clocks, source/contact tape, Pfaffian signs, and actual unrestricted positive gauge law \(\rho\) before multiplying by the signed raw source. Let \(Y\) be any calibrated exterior variable or partition (a shell tag, a collection of frozen links, or a block of true RG primitive labels with the correct physical marginal). Inside the fixed-exterior integral preserve every conditional mark, including the actual tilted law of remaining links. Use conditional means of **all** six raw readings, and only then form the determinant over two independent copies of the unconditional law.

## First orient the real row and preserve raw units

For the compressed native tape \((t_1,t_2,w_1,w_2,k_1,k_2)\), set \(\tau=(t_1,t_2)\), \(s=(-w_1,-w_2)\), and \(c=(-k_1,k_2)\), as in the orientation audit for the common-slope certificate. For unconditional means of the corresponding oriented coordinates, the raw readers are
\[
 -P_{\rm raw}=2(\bar\tau_2\bar s_1-\bar\tau_1\bar s_2),
 \qquad
 \widehat\delta_{\rm raw}=2(\bar\tau_2\bar c_1-\bar\tau_1\bar c_2).
\]
An orientation-preserving common row rotation is harmless *after* the map above. A common positive normalization converts both to physical normalized quantities via its square; using a conditional vacuum as though it were the total partition is not allowed.

## Exact mixing budget in the native exterior law

For a shell law restricted to a union of good tags \(G\), write \((\tau(Y),s(Y),c(Y))\) for the conditional six-vector. Suppose its common oriented first pivot satisfies \(\tau_1(Y)>0\) almost surely on \(G\), and \(T=\int_G\tau_1(Y)d\rho>0\). Define \(d\nu=1_G\tau_1(Y)d\rho/T\). Set \(r=\tau_2/\tau_1\) and, for \(j=s,c\), \(u_j=j_1/\tau_1\), \(v_j=j_2/\tau_1\), \(d_j=r u_j-v_j\). The minimum assumptions for the covariance presentation are finite squared moments of \(r,u_j\) and integrable \(v_j\) under \(\nu\); a uniform positive pivot and bounded rows suffice. Then the two raw sign readers restricted to \(G\) are exactly
\[
 \mathscr D_j(G):=2(\bar\tau_{2,G}\bar j_{1,G}-\bar\tau_{1,G}\bar j_{2,G})
 =2 T^2\big[E_\nu d_j-\operatorname{Cov}_\nu(r,u_j)\big].
\]
This follows by factoring \(T\) from each integrated row and expanding \(E_\nu d_j\). In particular positive local determinants may average to the wrong sign. The only harmful mixing is positive alignment of the slope and the relevant first component in the tilded coordinate, not the absolute curvature of every exterior link.

For any finite nested filtration \(\mathcal F_0=\{\varnothing,G\}\subset\cdots\subset\mathcal F_L\) on \(G\) (with conditional expectations taken under \(\nu\), **not** an unweighted shell law), put \(r_\ell=E_\nu[r\mid\mathcal F_\ell]\), \(u_{j,\ell}=E_\nu[u_j\mid\mathcal F_\ell]\). Orthogonality of unequal martingale increments gives
\[
 \operatorname{Cov}_\nu(r,u_j)=
 \sum_{\ell=1}^{L} E_\nu[(r_\ell-r_{\ell-1})(u_{j,\ell}-u_{j,\ell-1})]
 +E_\nu\operatorname{Cov}_\nu(r,u_j\mid\mathcal F_L).
\]
At a parent cell with child weights \(p_a\) under \(\nu\), the increment is exactly \(\sum_{a<b}p_ap_b(r_a-r_b)(u_a-u_b)\), where \(r_a,u_a\) are conditional means on the child. Thus each split can certify a signed contribution directly, or use only positive terms for an upper bound. In particular a split with opposite order in the two coordinates contributes nonpositively regardless of its spread or curvature cost. A leftover cell can be paid for with \(+\sqrt{\operatorname{Var}(r)\operatorname{Var}(u)}\), or not paid at all if antitonicity is certified there. The antitonicity bound follows from \(2\operatorname{Cov}(r,u)=E[(r-r')(u-u')]\) for iid conditional replicas. For interval-certified child means, use the outward upper value of the product of the two signed difference intervals; no independent excursion of physical source components between histories is introduced.

At any cell the triples of required child means are obtained by integrating the original conditional \((\tau_1,\tau_2,j_1)\); dividing by the positive cell \(\tau_1\) yields the exact \(r\) and \(u_j\) means. A fully calibrated terminal partition can avoid requiring pivot positivity at all subleaf configurations: use the finite exterior cell itself as \(Y\), so only its integrated \(\tau_1\) must be positive, and its native conditional integration is already carried out. This is an exact telescope for finite leaf moments, not a pointwise positivity statement. In particular all leaf \(d_j\) use conditional raw cell means, not conditional ratios prior to averaging.

## Include nonpivot exterior leaves by signed aggregate, not absolute mass

Let \(G^c\) denote all remaining physical tags, including failed pivots. Retain just one six-vector obtained by **signed integration** on \(G^c\), call it \((b_\tau,b_s,b_c)\). Write \(\omega(a,b)=a_2 b_1-a_1 b_2\). Then the full readers are
\[
 \mathscr D_j
 =\mathscr D_j(G)+2\big[\omega(\bar\tau_G,b_j)+
       \omega(b_\tau,\bar j_G)+\omega(b_\tau,b_j)\big],\qquad j=s,c.
\]
This is exact even if the complement pivot is negative or zero, and uses two independent histories with every orientation intact. A single outward signed aggregate envelope for the complement can therefore be inserted directly; the exact cross terms can be much smaller than the absolute residual throughout the exterior. A complemented interval inherits dependence on the actual unrestricted gauge law. One cannot silently drop the complement, or condition the gauge sampling on favorable same-history determinant signs. If needed, select the pivot direction from a fixed earlier calibration and verify it on each included leaf.

The sufficient signed certificate is simultaneous positivity of the two lower bounds \(2T^2(E_\nu d_j-\text{upper covariance})\), plus the respective exact signed complement corrections (if the good margin is positive, its raw lower scale uses a lower bound on \(T\)). The law and source calibrations must be verified at the original admissible \(N\), and all cutoffs are required for B08.3.3. The result is only an audit structure: no observations here bound actual leaf pivots, slope mixing, or signed complement on the unrestricted Wilson field.

## Negative control and gain

Take equally probable cells, raw \(t_1=1,t_2=\pm1\) and oriented \(u_s=r=\pm1,v_s=3/4\). Each local \(-P_{\rm raw}=1/2>0\); after actual independent histories and exterior averaging, global \(-P_{\rm raw}=-3/2<0\). Hence simply transporting signs of even fully integrated conditionals cannot work. With \(u_s=-r,\ v_s=-5/4\) the same local margin survives as global \(-P_{\rm raw}=5/2>0\) from the negative covariance. The naive absolute covariance bound one cannot certify either sign from the local margin. Both benchmarks set \(c_1=0,c_2=-1\) keeping \(\widehat\delta_{\rm raw}=2\). The exact checker separately validates binary shell covariance telescopes, complements with negative pivots, and original raw signs. No score change.
