# Original signed one-link resampling and the joint force law in all four directions

OpenAI Codex for Li Botao. On the cubic $N^4$ lattice use the masses and hypotheses of the [local Pfaffian derivative bound](local_pfaffian_force.md), $\beta=4/g^2$, $B=1+(N^{-1}+N^{-4})\log\beta$, and the original signed normalized measure $\nu_m$. Choose $J$ links such that no elementary plaquette contains two of them, allowing all four coordinate directions. Let $\nu_{\rm ext}$ be their signed exterior marginal. Given the exterior the pure gauge Wilson conditionals on the chosen links are independent. Replacing all the original chosen links by these pure conditionals leaves their exterior law unchanged and costs
$$
 \left\|\nu_m-\nu_{\rm ext}\prod_{e\;{\rm chosen}}
                   \mu_{\beta,e}(dU_e\mid{\rm ext})\right\|_{\rm TV}
       \le CJ\left(\beta^{-1/2}+B/\beta+\varepsilon\right)          \tag{1}
$$
for sufficiently large $\beta$ and $\varepsilon\le1/4$. The total variation convention here is the full variation norm. If $F_e$ is the original three-component Wilson gauge force in a left or right frame at each chosen link, then
$$
 \left\|(\mathrm{ext},(F_e/\sqrt\beta)_e)_*\nu_m
       -\nu_{\rm ext}\otimes
               \mathcal N(0,3I_3/2)^{\otimes J}\right\|_{\rm TV}
       \le CJ\left(\beta^{-1/2}+B/\beta+\varepsilon\right).        \tag{2}
$$
In particular (2) controls arbitrary bounded measurable joint tests of these forces and the entire exterior in the original signed ensemble on $g^2=K/\log N$ for $-d_0(\beta)/2\le m\le1/2592$.

## One-link $L^1$ Poincaré inequality

Given the exterior the normalized pure link density on the quaternion three-sphere is proportional to $e^{t\cos\theta}$ with $0\le t\le6\beta$; the angle $\theta$ is measured from the staple direction. Denote it by $\mu_t$. For each smooth scalar $p$ and $t\ge64$,
$$
 \int |p-\mu_t p|\,d\mu_t\le
      Ct^{-1/2}\int |\nabla p|\,d\mu_t .                           \tag{3}
$$
Here the gradient uses the unit three-sphere metric. To prove this write $r=t^{-1/2}$ and $w(\theta)=e^{t\cos\theta}\sin^2\theta$. The band $[r,2r]$ has radial probability bounded below universally: its mass is at least $ce^t r^3$, while the whole radial mass is at most $Ce^t r^3$ by $1-\cos\theta\ge2\theta^2/\pi^2$. For $0<v\le2r$, $\int_0^v w\le Crw(v)$ by $\sin v\ge2v/\pi$ and $t v^2\le4$. For $r\le v\le4r$ the lower bound $w(v)\ge c e^t r^2$ gives $\int_v^\pi w\le Crw(v)$. For $4r\le v<\pi$ one has
$$
 -w'(v)/w(v)=t\sin v-2\cot v\ge c/r .
$$
Indeed on $[4r,\pi/2]$ use $\sin v\ge2v/\pi$ and $\cot v\le1/v$, on $[\pi/2,3\pi/4]$ use $\sin v\ge1/\sqrt2$, and on the remainder use $t\sin v-2\cot v\ge c[t(\pi-v)+(\pi-v)^{-1}]$. Integration gives the same upper-tail bound there.

For each fixed $a\in[r,2r]$ and each angular direction $n$ in the two-sphere, integrate $|p(\theta,n)-p(a,n)|$ along the radial segment. Fubini with the preceding lower and upper tail bounds estimates its radial expectation by $Cr$ times the radial expectation of $|\nabla p|$. Compare now two independent directions at radius $a$. The mean of their absolute value difference is bounded by $\pi\sin a$ times the spherical mean of $|\nabla p|$ at $a$: integrate over their connecting great-circle segment and use rotation invariance of the point at each fixed segment fraction, with angular length at most $\pi$. Average $a$ with the band-conditioned radial law; its probability cost is bounded. Comparing two independent $\mu_t$ samples by the two radial segments and this angular segment proves (3). The gradient norm is bounded by twice the sum of the three absolute left generator derivatives in the fundamental normalization.

## Restoration of the signed exterior marginal

Write $t_e$ for the magnitude of the selected link's staple coefficient. It depends only on the exterior. With $q_P=\operatorname{tr}_{\bf2}U_P/2$, the maximal scalar product with that staple gives at each field
$$
 0\le6-t_e/\beta\le
                \sum_{P\;{\rm incident\ at}\ e}(1-q_P).
$$
Each of these six defects has original signed expectation bounded above by $CB/\beta$, by (3) of the [spatial pressure estimate](physical_running_pressure.md) and the [electric plaquette derivative](physical_running_force.md). The defects are bounded between zero and two. Passing to the absolute variation adds at most $C\varepsilon$ from the [signed partition comparison](sign.md), with zero negative mass for $m\ge0$. Hence the absolute-variation expectation of $6-t_e/\beta$ is at most $C(B/\beta+\varepsilon)$. The absolute-variation probability that any $t_e<\beta$ is at most $CJ(B/\beta+\varepsilon)$.

On the remaining exterior apply (3) to the original $P_m$ in each chosen link with all other arguments fixed. Iterating independent pure conditional averages gives a mean absolute difference from its complete conditional average bounded by $C/\sqrt\beta$ times the conditional integral of the sum of all $J$ one-link gradient norms, by conditional Jensen and telescoping. Integrating with the unaltered pure Wilson exterior marginal and dividing by its signed mean Pfaffian identifies precisely the variation in (1). Each integrated derivative is bounded by the [local minor estimate](local_pfaffian_force.md). On the discarded exterior the absolute difference of the original density and its conditional average costs at most twice the original absolute variation there. This proves (1), including exteriors having zero signed density.

## Pushforward of the genuine pure one-link conditional

At fixed exterior the force has magnitude $t\sin\theta/2$ and isotropic direction under the pure conditional: multiply the quaternion by the inverse staple direction on the appropriate side. The three Cartesian force components are its imaginary vector times $\pm t/2$, up to a fixed orthogonal transformation. Put $z=\sqrt t\sin\theta\,n$. Apart from normalization its three-dimensional Lebesgue density on $|z|<\sqrt t$ is
$$
 \frac{\exp[t\sqrt{1-|z|^2/t}]+\exp[-t\sqrt{1-|z|^2/t}]}
      {\sqrt{1-|z|^2/t}} .
$$
The negative real hemisphere has probability at most $Ct^{3/2}e^{-t}$. On the positive hemisphere with $|z|\le t^{1/8}$, the positive exponential after division by $e^t$ is $e^{-|z|^2/2}[1+O(t^{-1/2})]$, uniformly by the Taylor remainder $C|z|^4/t$. The Jacobian differs from one by at most $Ct^{-3/4}$. The complement of this central region has probability at most $Ce^{-c t^{1/4}}$ after enlarging constants, using $|z|\le\sqrt t\,\theta$ and the same radial Gaussian upper and band lower bounds used in (3). The standard Gaussian has the same tail bound. Normalization therefore gives total variation distance at most $Ct^{-1/2}$ from the standard three-dimensional Gaussian.

Scaling $z$ gives the conditional force $F_e/\sqrt\beta$ and the comparison Gaussian of covariance $t_e I_3/(4\beta)$. For $\beta\le t_e\le6\beta$ the Gaussian density differentiated in this scalar variance has uniformly bounded $L^1$ norm, as is seen directly from its constant and quadratic terms. Thus its distance from covariance $3I_3/2$ is bounded by $C(6-t_e/\beta)$. Telescope the independent conditional product and integrate against the variation of the actual exterior marginal, bounded by the pushed-forward original variation. Combine the preceding expectation and bad-exterior bounds with (1) and variation contraction under pushforward. This proves (2).

## Original Majorana tensors with bounded fine support

Fix a set $S$ of at most $s$ fine sites, with arbitrary positions and times, and retain all spin and color coordinates on those sites. Replace $P_m$ in the numerator by its entire alternating complementary tensor $P_{m,2k}^S$ on this subspace. Keep $Z_m$ as the vacuum denominator for every degree. Equations (1) and (2) hold with these tensor-valued measures and their true exterior marginals, with $C$ replaced by $C_s$, simultaneously for $0\le k\le6s$. The variation uses comass in the finite source space. In particular bounded tests of the whole exterior may include gauge-dependent local rows on $S$ determined by that exterior, with their deterministic norms retained.

On $H_0>d_0I$ all compressed local covariance entries on $S$ are bounded by (1) of the [local inverse estimate](local_pfaffian_force.md). Finite Pfaffian expansion bounds the complete restricted comass by $C_s|P_m|$ there. On the full compact domain the fixed-site tensor has one-link degree at most 24 as before; its comass-weighted Lifshitz estimate therefore bounds the probability of the complement by $\varepsilon$ in this tensor's own absolute law. Accordingly its entire absolute integral is at most $C_s Z_{\rm abs}/(1-\varepsilon)$. In an integral with any $0\le w\le 6$ one may bound its good-set contribution by $C_s\int w|P_m|$ and its bad-set contribution by $6\varepsilon$ times its own full absolute integral, with the Wilson weight in every term. Taking $w=6-t_e/\beta$ gives the same rough-staple and Gaussian-variance bounds as in the vacuum proof.

Differentiating its Pfaffian formula in a chosen link inserts one more bilinear with two endpoint-supported rows and uniformly bounded coefficients, in their original Grassmann order. Its derivative comass is bounded by a numerical multiple of the restricted $(2k+2)$-row comass on $S$ enlarged by those two endpoints. Its absolute integral is therefore bounded by $C_{s+2}Z_{\rm abs}/(1-\varepsilon)$, including at kernels. The $L^1$ Poincaré proof uses only integration of path derivatives and the triangle inequality and so applies to this tensor norm. These two estimates replace exactly the vacuum gradient and vacuum staple estimates in the proof. The same joint product law and error follow with the actual signed tensor exterior marginal. The constants depend on the bounded number of fine sites; this argument does not sum them over a growing four-dimensional physical block.

## Simultaneous full-source estimate

With $h=m+d_0>0$, the same statements (1) and (2) hold for the **entire** $2k$-row tensor on all $12V$ fine coordinates, with the right side multiplied by $h^{-k}$ and a universal constant independent of $k$, for $0\le k\le6V$. Their normalizations use $Z_m$ throughout. This retains the complete source tensor in the gauge frame of the chosen original coordinates.

To see why the differentiated link costs no additional inverse power of $h$, work on $H_0>d_0 I$ with $H=H_0+mI$. The real symmetric $H$ acts trivially on spin, hence commutes with the unitary charge matrix. The actual skew covariance factors as
$$
 D_W^{-1}C^{-1}=
 H^{-1/2}\big[(H^{-1/2}D_WH^{-1/2})^{-1}C^{-1}\big]H^{-1/2}.
$$
The middle skew factor has operator norm at most one. For any set of even complex rows, compression by those rows times $H^{-1/2}$ has absolute Pfaffian at most the product of the individual transformed row norms: orthonormalize their span, use the determinant bound for the skew compression, and use the Gram determinant for the row change. Each of the $2k$ unrestricted original unit rows costs at most $h^{-1/2}$. Each of the two *specified* endpoint coordinate rows generated by a link derivative has transformed norm bounded independently of $h$ by the [local heat-kernel bound](local_pfaffian_force.md). Thus on the good event both the original comass and every mixed comass with the two ordered endpoint rows fixed are at most $C h^{-k}|P_m|$. The endpoint rows are fixed in the individual tensor; the bounded derivative of the hopping coefficient can be put back after estimating its absolute integral. A saturated top-degree derivative vanishes.

Each such mixed tensor has the same original single-link polynomial degree, so its **own** absolute comass measure gives probability at most $\varepsilon$ to the bad set. This restores both the full comass and its derivative bounds after integration with cost $(1-\varepsilon)^{-1}$. The weighted bad-exterior estimate in the preceding section uses $Ch^{-k}$ in place of $C_s$. The variation proof then gives the stated simultaneous result.

For rows with Euclidean norm bounds $u_i$ and nonnegative source radii $r_i$, summing the comparison over even subsets costs at most
$$
 CJ(\beta^{-1/2}+B/\beta+\varepsilon)
 \cosh\!\left(h^{-1/2}\sum_{i\;{\rm source\ labels}}r_i u_i\right).
$$
Each selected product is charged exactly once in its original Grassmann order, since its elementary symmetric sum is bounded by the corresponding power divided by the factorial. For prescribed fixed physical resolutions and bounded total radii-weight with $\sum_i r_i u_i\le C\sqrt a$, the hyperbolic cosine tends to one since $a/h\le C_K a(1+\log N)$. Equation (1) permits the same pointwise gauge-dependent rows on the two joint link measures. In (2) the tested rows may depend on the retained exterior and force variables. Auxiliary histories determined by these variables may be integrated with their actual normalized positive conditional kernels.
