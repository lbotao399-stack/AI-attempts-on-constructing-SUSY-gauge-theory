# Signed normalization and all Wilson cofactors on arbitrarily long thermal tori

Use the spatial Neumann threshold $d$ and the disjoint spatial boxes of the [rare-box comparison](rare_spatial_boxes_negative_gap.md), with spatial side $N$, volume $M=N^3$, minimum box volume $L^3$, and arbitrary temporal period $n\ge3$. At logarithmic spatial running and all sufficiently large $N$, take $-d/2\le m\le0$. The following proof also applies at any fixed fraction $m\ge-(1-\eta)d$ of a [sharper proved threshold](sharp_spatial_negative_window.md), with constants depending on $\eta>0$. Write $h=m+d$. Let $Z_m$ be the true antiperiodic signed partition, and $Z_{F_k}$ the Haar integral of its unnormalized degree-$2k$ source comass, the product of all but the $k$ smallest paired singular amplitudes with the same Wilson weight. Uniformly up to the maximal possible source degree,
$$
             Z_{F_k}/Z_m\le h^{-k}
                    \exp[C_\eta ndM e^{-c_\eta L^3}] .                 \tag{1}
$$
In particular the intensive log sign cost is bounded by $C_\eta d e^{-c_\eta L^3}$ for **every** temporal length. At fixed spatial $N$ the total loss in (1) can grow with $n$. On isotropic refinement and even for $n$ growing as $\exp(c'_\eta L^3)$ with $0<c'_\eta<c_\eta$, the exponential factor tends to one. The estimate includes the first unprotected singular pair without dividing by a vanishing physical Pfaffian.

**A common pointwise bound for all degrees.** In the positive comparison mass add $d$ at each site of a bad box and let $P$ project on all spin-color coordinates over the union of these sites at every time. Let $D$ be that comparison Dirac operator, $H=(D+D^*)/2$, and write $D=H^{1/2}(I+iJ)H^{1/2}$ with $J$ Hermitian. Then $H\ge hI$, and the [local inverse comparison](rare_spatial_boxes_negative_gap.md) gives $\operatorname{Tr}(P H^{-1})\le C_\eta V_{\rm bad}$, where $V_{\rm bad}$ counts bad spacetime sites. Indeed the spatial covariant-Laplacian heat bound holds in every gauge field including both spin seams. At fixed fraction $\eta$, a convex combination of $H\ge hI$ and $H\ge W_s-(1-\eta)d I$ gives $H\ge(\eta/2)W_s+(\eta/2)dI$.

If $D_m$ is the unmodified Wilson matrix, its exact factorization is
$$
 D_m=H^{1/2}(I+iJ)
  [I-d(I+iJ)^{-1}H^{-1/2}P H^{-1/2}]H^{1/2}.
$$
The correction inside brackets has trace norm at most $d\operatorname{Tr}(PH^{-1})$ because $\|(I+iJ)^{-1}\|\le1$. Every exterior power of a matrix $I+X$ has norm at most $\exp(\|X\|_1)$: its $j$th singular value in decreasing order is bounded by $1+s_j(X)$ by min–max on the complement of the first $j-1$ right singular vectors of $X$. Let $b=12Mn$ be the spin-color dimension. Each degree-$(b-2k)$ exterior power of $H^{1/2}$ has norm at most $(\det H)^{1/2}h^{-k}$, by deleting its $2k$ smallest positive square-root eigenvalues. Every singular value of $I+iJ$ is at least one, so the exterior norm of its factor is at most $|\det(I+iJ)|$. Taking the product of these four bounds yields
$$
   \|\Lambda^{b-2k}D_m\|
       \le |\det D|h^{-2k}\exp[C_\eta d V_{\rm bad}].
$$
The unitary charge matrix preserves singular values. Each singular value of the skew Majorana matrix occurs in a pair and the comass squared is exactly this exterior norm, also on kernel strata and at top degree. The comparison Pfaffian is positive with square $|\det D|$ in the original unit orientation. Thus the pointwise comass is bounded by the comparison Pfaffian times $h^{-k}\exp[C_\eta d V_{\rm bad}]$.

**Actual normalization.** Under the positive comparison law each bad box of volume $v$ has conditional probability at most $e^{-c_\eta v}$ for all links outside that box, uniformly in $n$. Distinct boxes use disjoint internal spatial links. Iterating those conditionals bounds the expectation of the exponential in the last paragraph by
$$
 \prod_{B\;\mathrm{spacetime\ boxes}}
       [1+(e^{C_\eta d |B|}-1)e^{-c_\eta |B|}]
    \le \exp[C'_\eta ndM e^{-c'_\eta L^3}].
$$
Here $d\to0$, $e^u-1\le u e^u$ for $u\ge0$, and the sum of box volumes is $nM$. The [original positive-transfer lower bound](rare_spatial_boxes_negative_gap.md) costs the same exponential in comparing $Z_m$ from below with the comparison partition. This proves (1). Smooth or rough spacetime rows can depend arbitrarily on the links if their individual norms are bounded, by the defining multilinear comass.

**All static color sectors.** Let $Z_{R,m}$ be the thermal trace in the invariant space after adjoining a finite unitary representation $R$ of the spatial gauge group. Its fixed-holonomy expression inserts the conjugate character, bounded by $\dim R$. Positivity of the charged transfer and (1) at $k=0$ give
$$
  0\le Z_{R,m}/Z_m\le (\dim R)\exp[C_\eta ndM e^{-c_\eta L^3}].
$$
A sharper odd-sector bound follows by transfer min–max on that same charged space. The original Fock density is at most the comparison density; this comparison preserves color and fermion parity. In the comparison the charge-character insertion in the periodic minus antiperiodic difference has modulus bounded by its dimension. At every holonomy the two positive Pfaffians have log ratio of absolute magnitude at most $12M(1+h)^{1-n}/h$ by the spatial-block winding series. To bound the absolute pointwise difference of positive numbers $a,b$ with $|\log(a/b)|\le u$, use $|a-b|\le u(a+b)$. The two positive comparison partitions satisfy $Z_{\rm per}\le Z_{\rm ant}$ by the physical parity closure. Dividing by the true thermal partition yields
$$
 \frac{Z_{R,-,m}}{Z_m}\le (\dim R)\frac{12M(1+h)}{h}
    \exp[-n\log(1+h)+C_\eta ndM e^{-c_\eta L^3}] .
$$
In particular even unrestricted static charges cannot supply a dynamical odd state with finite physical excitation energy in this interval: at each fixed spatial volume taking $n$th roots removes the dimension, and the original vacuum is even. For intertwiners between successive static spaces, rectangular trace Hölder gives the product of their norms times the corresponding sector ratios to the powers of the normalized time gaps, as in the [original nonnegative-mass static theorem](../../../stage35_followup_20261124/sources/static_charge_partition_bound.md). Arbitrary projected negative Ward masses below the displayed interval still need their own source and normalization estimates.
