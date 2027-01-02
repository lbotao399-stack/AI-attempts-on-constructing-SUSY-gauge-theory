# Nonexpansive rooted tangent of the actual fixed-wave Stax map

Scope: a single fixed actual wave, with the original Cadre/Fray/Timer support norm. This supplies a linearized root estimate at this exact part of the selected Shop, with no Cauchy reciprocal-radius price. It does not estimate the preceding Banker block, the subsequent FeeD/roomV map, or a complete marked hierarchy.

## 1. Exact native recursion and tangent envelope

Use Stax.lamp with the actual fixed kernel K=Omega.linse i from the preceding fixed-wave source. Source Park.payX/truth and Match.Outcrop.musicV show that K(X,D,Y,F) is complex-linear in the exterior input F on each actual evaluation; its geometry tests alpha_t and coll_T are fixed with respect to the marker. The actual combined positive kernel price is q=Omega.note+Omega.note (the same as Match.Page.honor; realP identifies the actual kernel on the base). Let r(X,D) be the existing unmarked Fray price envelope and let a(X,D) be a nonnegative Fray envelope for the incoming tangent H(X,D)=partial_v B(v)|_0, after scaling back to the true source coefficient. Assume a(X,D)=0 for o notin X for one actual rooted mark o. The base Timer and Pitch are the same actual fixed ones. The following is a linear estimate in a, so no smallness of a is required; a suitably small v-disk ensures the analytic differentiation at 0, as in the previous packet.

Let U(t)=chip(cribR q,r) be the nonnegative formal coefficient evolution of the literal scalar envelope. Let

    V(t)=partial_epsilon chip(cribR q,r+epsilon a)|_0.

This is a formal coefficient of epsilon, not an actual change of physical arrays. Cadre.Pawn.ramp, peel and dash imply:

    V(0)=a,
    d V_XD/dt =
      sum_Y sum_{G in drum(X,Y,D)} q(Y)
         sum_{J in G} V_{J,D∩J}(t) prod_{j in G\{J}} U_{j,D∩j}(t).

Empty G contributes zero. This is coefficientwise exact and nonnegative by induction. Each term has exactly one differentiated input leaf J, and all other input leaves are original undifferentiated values. No new multiplicity is introduced; in particular a leaf set G is disjoint (drum_p), not a numbered sequence. The 1/(n+1) in ramp is kept exactly, as are the power series product coefficient divisors. The actual complex tangent coefficients of chip(K,B(v)) are bounded in Fray by the corresponding V coefficients: at degree zero this is a; the inductive step is the product rule over one selected J, Stax.Flow.Fray.vert, then the actual fixed Pitch.plays bound q(Y) and Fray.sumP. Exact complex-linear K entails no extra derivative term. Every nonzero V coefficient has o in X since J contains o and X=Y∪robe(G). This is an exact structural support assertion; no argument using accidental numerical zeros or a changed physical root.

## 2. Rooted norm and sharp combinatorial bound

Use the native Cadre.Motte.duty weight, which is kappa for a NONEMPTY mask D and 1 for the empty mask. It is NOT kappa^card(D). For kappa>=1, disjoint input leaf supports and D⊆robe(G) give the exact bijection D↔(D∩j)_j and the inequality duty(D)≤prod_j duty(D∩j). This is the same rope/nodeV operation in the original unmarked flow, now with the distinguished J using V rather than U. For integer n>=0 and t>=0 put

    u_n(X,t) = sum_{D⊆X} duty(D) sum_{j=0}^n [t^j]U_XD * t^j,
    v_n(X,t) = sum_{D⊆X} duty(D) sum_{j=0}^n [t^j]V_XD * t^j,
    w_t(X) = exp((L-w*t)*b(X)),
    M_n(t) = sum_{X contains o} w_t(X) v_n(X,t),
    H_n(t) = sum_{X contains o} b(X) w_t(X) v_n(X,t).

Here b is the original Tour width function, s the same span constant, L the original wu, and w the original time weight wPsi. The dummy series variable in [t^j] is independent of its evaluation at t. In native terms u_n is seed_v U kappa n t, v_n is seed_v V kappa n t, and M_n is serif V kappa L w b o n t. Since every marked V is rooted, this is also the entire sum of all nonzero marked output supports.

Timer.book gives at every site x and all t in [0,1] (also [0,2] when using the actual time-two Timer)

    sum_{X contains x} u_n(X,t) w_t(X) <= gamma.

At a fixed Y, sum the undifferentiated leaves over arbitrary subsets of blaze(Y), after deleting the distinguished J. Dropping disjointness and the exclusion of J only enlarges this positive sum, and Cadre.Coral.hymn_v gives <= exp(gamma*|Y|). The original Tour.loom implies w_t(X)<=w_t(Y) prod_j w_t(j) for each drum term, using L-w*t>=0. The actual marked J is uniquely distinguished by the derivative, and X=Y∪robe(G) is unique; hence summing over marked X then over Y, G, J is bounded by

    sum_{J contains o} v_n(J,t) w_t(J)
        * sum_{Y meeting J} q(Y) w_t(Y) exp(gamma*|Y|).

No term with o in Y but o absent in the marked J is allowed, because all marked input V_J are rooted. This is why the usual unmarked d*gamma term (kernel itself covering the observation root) is absent. In particular, no additional factor |G| needs to be paid after summing over the distinguished J: the map (G,J)->(J,G\{J}) is injective and its inverse inserts J.

Since w_t<=w_0 pointwise, original Timer.tight and Coral.beam bound the inner sum by |J| c. Thus the truncated derivative source satisfies

    sum_{X contains o} w_t(X) sum_D duty(D)
              partial_t V_{X,D}^{(n+1)}(t)
         <= c sum_{J contains o} |J| w_t(J) v_n(J,t)
         <= s*c H_{n+1}(t),

where the first bound drops only positive terms of total series degree exceeding n, and the second uses v_n<=v_{n+1} and Tour.rate |J|<=s*b(J). This same inequality also proves the result with a whole marked family rooted at o; derivative coefficient signs were already bounded before summing.

## 3. Differential estimate and time-two actual derivative

Differentiate the finite nonnegative polynomial sums times w_t, using the exact native derivative of w_t (Cadre.Vast.zerk). For each truncation n+1,

    M'_{n+1}(t) <= (s*c-w) H_{n+1}(t) <= 0,

because Timer.debt is exactly s*c<=w. M_0(t) also decreases directly. At t=0 every truncation yields the same initial quantity

    M0 = sum_{X contains o,D⊆X} duty(D) a(X,D) exp(L*b(X)).

Therefore monotone convergence of the nonnegative series, with the finite-support envelope sums, gives

    sum_{X contains o,D⊆X} duty(D) exp((L-w*T)*b(X))
                 sum_{n>=0} coeff_n(V_XD) T^n <= M0

for T=1 (and T=2 with the original time-two Timer). No Cauchy radius, physical gap, or additional volume factor occurs. For a fixed X,D the time-two estimate gives geometric absolute summability of the true tangent coefficient evaluated at t=1. The termwise derivative of the actual Stax.lamp is witnessed by the same small analytic v-disk and Match.Outcrop.growing's time-two convergence or its derivative-Cauchy majorization on a smaller disk; this is only a justification of the identity, not the quantitative tangent tariff. Stax.Sil.Cell/rem_K shows passage from summable Fray coefficient witnesses to actual Vow.lasting with exactly the same fixed completion guard zenS. On failed guard the remainder is identically zero for every v. Thus the bound is for the actual derivative of the fixed-wave output, not only for the formal auxiliary power series.

The marked kernel-only birth term in Stax.lamp is independent of v, so the actual derivative is the original H plus the derivative of rem_X, with no additional term. Expand the latter as above; the bound applies to their combined positive envelope V. It is also possible to take a finite linear sum of source roots by triangle inequality without an extra multiplicity per root.

## 4. Separate relative remainder with original spare support radius

For 0<=ell and ell+alpha<=L-w*T with alpha>0 (same Tour reserve as in Timer.font/pay), differentiate the positive truncated tangent remainder V(t)-a with the *fixed* weaker weight exp(ell*b(X)). The same distinguished J bound applies for this weight: unmarked root sums are bounded by gamma because exp(ell*b)<=w_t; kernel root sum by c because exp(ell*b)<=w_0. From b exp(-alpha*b)<=1/alpha (b>=0) and Tour.rate,

    sum_{J contains o} |J| exp(ell*b(J)) v_n(J,t)
        <= (s/alpha) M0.

Integrating and passing to the nonnegative limit gives the rooted norm of the differentiated relative remainder <= T*s*c*M0/alpha. This is not a separate kernel birth tariff; it comes from exactly one incoming tangent appearing in the actual nonlinear part. It holds even when a is large, provided the derivative exists on the actual small analytic disk. If the kernel itself varies, an extra inhomogeneous tangent term appears, and this fixed-wave estimate does not apply unchanged.

The original selected Shop uses these same physical widths and duty weights. To compose this result through unbounded RG levels, one must separately bind the support and engineering-dimension transfer of the preceding Banker block, and the FeeD/roomV tangent of the actual force/regular decomposition. This proof does not eliminate those factors or assume the output norm at L-w equals the next level's input norm. No native formal gate or score claim.
