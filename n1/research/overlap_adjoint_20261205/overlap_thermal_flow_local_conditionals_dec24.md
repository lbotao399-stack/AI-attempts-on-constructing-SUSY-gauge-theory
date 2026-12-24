# Local conditional integrals for the subtracted thermal flow comparison

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, C14.1 at C18 and D01. Li Botao, operator. OpenAI Codex GPT-6 /root. Input main **e83e3c34c00a9a8dab7eb83c2b98f9b35fdb4e46**. 24 December 2026 Pacific time. The first missing estimate is the tilted probability in [flow comparison (1)](overlap_thermal_flow_comparison_dec24.md), merged #801.

Keep the complete smooth gauge weight $d\mu_\beta$, the fixed thermal spin and the original adjoint half overlap. Use $N=32\cdot3^i$, $V=N^4$, $\ell=1+\log\beta$, with $\beta/\log N$ in a compact positive interval, and $s$ the reciprocal of the largest dyadic length through $\beta^{19/25}$. With $H$ the fine Wilson kernel and $\Gamma$ chirality let $A=\Gamma D=(\Gamma+\operatorname{sign}H)/2$, so $|D|^2=A^2$. Keep exactly the scalar and measure in flow comparison:

$$
 F_s=\operatorname{Tr}\left[
      \tfrac14\log(A^2+s^2)
      -\tfrac14\,s^2(A^2+s^2)^{-1}
      -\tfrac18\,s^4(A^2+s^2)^{-2}\right],
 \qquad d\nu_s=\frac{e^{F_s}d\mu_\beta}{\int e^{F_s}d\mu_\beta}.
$$

All assertions about this probability keep the original gauge integration domain. No uniform mass is substituted for a physical terminal source.

## 1. Local approximation with an error for the changed links alone

For every fixed $M>0$ there is a real gauge-invariant action $S_s$ which is a sum of one term per site. The term at a site uses only links within distance $R_0\le C_M s^{-1}\ell^2$ of that site in the fine lattice. It satisfies

$$
 \boxed{\begin{aligned}
 |F_s(U)-S_s(U)|&\le C_M V\beta^{-M},\\
 |(F_s-S_s)(U)-(F_s-S_s)(U')|&\le C_M |X|\beta^{-M}
 \end{aligned}}                                                       \tag{1}
$$

for any two admitted fields $U,U'$ agreeing off a set $X$ of positive links. Distances from sites to links are graph distances to their closest endpoints. The second bound is uniform in the fixed exterior, including when one admitted endpoint has a massless kernel.

To prove it, use the uniform Hermitian Wilson gap on the collar from [the half overlap proof](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64) and [winding law §1](overlap_winding_law_dec22.md). Thus for fixed positive $a,B$ one has $a\le |H|\le B$, and $H$ has nearest-link range. For $k\ge1$ approximate the sign by

$$
 H B^{-1}\sum_{j=0}^k {2j\choose j}4^{-j}(1-H^2/B^2)^j.
$$

The tail on the spectral interval has norm at most $C e^{-c k}$ by the binomial series, since $0\le1-H^2/B^2\le1-a^2/B^2<1$. The resulting Hermitian approximation to $A$ has norm at most two on the admitted fields and has link range at most $2k+2$. To bound the change of the scalar function of $A$ in operator norm, put the two positive matrices $A^2+s^2$ and its approximant in the logarithm integral and in the two inverse powers. The logarithm difference is bounded by the difference of the squares times $\int_0^\infty (u+s^2)^{-2}\,du=s^{-2}$. The inverse difference uses the resolvent identity, yielding the same factor after multiplication by $s^2$. For the inverse squares first telescope the two inverse factors, giving at most twice the same factor after multiplication by $s^4$. These estimates require no inverse at zero height.

On the real interval $[-2,2]$, approximate the scalar of $A$ by a real polynomial of degree $n$. In the ellipse parametrized by $z=w+w^{-1}$, $1\le |w|\le1+s/10$, one has $|\operatorname{Im}z|\le s/4$. Hence $\operatorname{Re}(z^2+s^2)\ge15s^2/16$. The principal logarithm is analytic on the ellipse and the function including the two subtractions has modulus at most $C(1+|\log s|)$. Laurent coefficient bounds on the outer circle give, after summing the tail of the symmetric powers $w^j+w^{-j}$, a uniform error at most

$$
 C(1+|\log s|)\,s^{-1}\exp(-c s n).
$$

Each symmetric power is a real polynomial in $z$, by the recurrence with initial values $2,z$. The outer circle may be used since the function is analytic in a neighborhood of it. Thus this polynomial and the sign polynomial give an operator approximation of the full scalar with error $C[s^{-2}e^{-c k}+(1+|\log s|)s^{-1}e^{-c s n}]$.

For $j=0,1,\ldots$ choose $k=\lceil C_M(\ell+j)\rceil$ and $n=\lceil C_M s^{-1}(\ell+j)\rceil$ in that construction. Taking $C_M$ large makes the diagonal trace error per site at most $C_M\beta^{-M-8}e^{-j}$. At each site the resulting formula is a real gauge-invariant polynomial in the hopping matrices on a radius at most $C_M s^{-1}(\ell+j)^2$. This follows by matrix multiplication along nearest-link paths, preserving their original thermal signs. Covariance of the polynomials and the spin-color trace at the site give gauge invariance. Take $S_s$ from $j=0$. Telescope the differences of successive site approximants to the exact diagonal trace. At any given $j$ the correction cancels between the two fields at every site whose neighborhood misses $X$. At most $C|X|(1+C_M s^{-1}(\ell+j+1)^2)^4$ sites can remain, even when neighborhoods wrap around the torus. The correction is bounded by $C_M\beta^{-M-8}e^{-j}$ at each site for each endpoint. The sum is bounded by $C_M|X|\beta^{-M}$, since $s^{-4}\le\beta^{76/25}$ and the remaining sum costs at most a fixed power of $\ell$. Summing the original per-site error instead proves the first bound of (1).

## 2. Conditional comparison in the same tilted problem

Use $d\widetilde\nu_s\propto e^{S_s}d\mu_\beta$ on the same domain. For fixed exterior $W$ of an array $X$ of free positive links with a nonzero conditional integral, the density ratio of the normalized $X$ laws under $\nu_s$ and $\widetilde\nu_s$ belongs to

$$
          [e^{-C_M |X|\beta^{-M}},\,e^{C_M |X|\beta^{-M}}].             \tag{2}
$$

Indeed the log of the ratio before conditional normalization has oscillation at most the second bound of (1), and the normalizing integral lies between its lower and upper exponentiated endpoints. This comparison uses the same collar factors, admitting precisely the same completions in both laws.

Now take disjoint arrays $X_i$ whose link supports are separated by more than $2R_0+4$ in fine lattice distance. The conditional law of their union under $\widetilde\nu_s$ given $W$ is a product of its individual array laws. Each term of $S_s$ meets at most one array. Each gauge factor meets at most one array as well, so even the hard support of the smooth weights factors. Given any events $E_i$ each depending only on $W$ and $X_i$, their joint conditional probability under the original tilted $\nu_s$ is bounded above and below by the product of the corresponding $\widetilde\nu_s$ conditional probabilities times the factors of (2) at $|X|=\sum_i|X_i|$. These are pointwise bounds for admissible exteriors wherever the conditionals exist.

Use this in the length-$r$ cubes of [segment averages §1](overlap_path_frames_dec20.md), where $r$ is the largest ternary length through the fixed small multiple of $\beta/\ell^2$. Retain in $W$ a layer of thickness $2R_0+4$ around every cube boundary and let $X_i$ be the core links of the $i$th cube. The layer thickness is $o(r)$. Let $E_i$ be **both** conditions assigned to that closed cube in segment averages: every internal rectangle tested there, and the original-frame corner-edge test on the 32 edges. Each $E_i$ depends only on $W,X_i$. In particular any rectangle or edge contained in the layer remains fixed and its test is kept. The complete event $\mathcal G$ in flow comparison is the intersection of these events. Write $q_i(W)=\widetilde\nu_s(E_i\mid W)$ with value zero if the fixed data already violate the test. Then

$$
 \boxed{\displaystyle
 e^{-C_M V\beta^{-M}}\,\mathbb E_{\nu_s}\prod_i q_i(W)
     \le\nu_s(\mathcal G)\le
 e^{C_M V\beta^{-M}}\,\mathbb E_{\nu_s}\prod_i q_i(W).}               \tag{3}
$$

The marginal on the layer is the original tilted marginal, including all configurations there. If desired the first line of (1) gives the same comparison with $\widetilde\nu_s$ on that marginal, changing only the constant. No lower bound on the right-hand product integral follows from the small thickness of the retained layer alone. In particular fixing the layer can already force a failed boundary rectangle.

For a probability $P$ on the layer with density relative to its actual marginal $P_W$, the entropy inequality in (3) gives
$$
 -\log\nu_s(\mathcal G)\le C_M V\beta^{-M}
       +D_{\rm KL}(P\Vert P_W)+\sum_i\mathbb E_P[-\log q_i(W)].       \tag{4}
$$
For a positive product integral, equality for the last two terms minimized over $P$ follows by subtracting the relative entropy to the normalized product tilt of $P_W$. For a zero product integral those two terms have infinite sum for every such $P$. The entropy budget $O(V\beta^{-3-\epsilon})$ and the average per-cube log cost $O(\beta^{1-\epsilon}/\ell^8)$ suffice, since $V/r^4=O(V\ell^8/\beta^4)$.

At $M>4$ the comparison error is smaller than the required per-site rate. The reference for the physical comparison remains the full Majorana integrals $Z_v$ and $Z_m$ in #801. Exact kernels and charged sectors remain in the full measures and their denominators. Equation (3) counts only fields passing the original event. The product cost, C14.1, terminal normalization and the score remain open.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_thermal_flow_local_conditionals_dec24.py
