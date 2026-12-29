# Independent review of the two-ball relative bound

**Disposition.** Accept the deterministic finite-buffer theorem of 29, including the endpoint $\delta_n\asymp n^{-2}$, with the qualifications below. The proof works for the displaced smooth comparison plane at one sufficiently fine fixed mesh. The proof of the determinant ratio and finite roster of paired minors also works. I found no basis here for a lower bound on the integrated physical witness. [The bridge to 04](BRIDGE04.md) supplies an explicit detector constant, a necessary and sufficient local test for the joint bare trace and weighted row bounds, a counterexample to an automatic implication between the two weight estimates, and a sufficient integral test.

I read both 29 papers and the three Lean sources. Source names below refer to [the line and hash register](SOURCES.tsv). The reference snapshot is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The historical unit-period surplus-eight witness and the paired witness on the selected hierarchy have different conclusions (Catalog 8926, Adoption 3–14, SpinLimits 348–386). The U05 common physical law, cutoff-first order of limits and remaining physical hypotheses are those of Score 76,98 and CommonSource 5–13.

## 1. Scope and order of choices

Use periodic fundamental links, trivial imposed center, four antiperiodic spin directions and the complete site metric. The comparison in Bands 24–38 has $j=4$, $M=L^{N-s}>1$, $M\theta_M=1$. The measured box has $j=1$ and a different slope factor. Stationary 50–69 inserts an auxiliary operation preserving the bra. The additional smooth tests in Probe 40–92 require actual draws, waves and the centered exponential. These are three distinct statements. The observation spacing $a=a_s=(n_0L^s)^{-1}$ is fixed before varying $N>s$ or the period (Blocking 335–362). The spin signs on lifted paths are $(-1)^{\sum w_\mu}$ (Regulator 19–56).

Choose the two disjoint balls in a fixed embedded region of the unit reference torus with a positive margin. Keep their radii and positions fixed, choose a common small size $\rho$, then choose $a$ sufficiently small. For sparse observation choose the stride first as in Probe 133–172, take $K\mid n$, enforce the cap of Sparse 28–101 and take the side large enough. The hierarchy permits this choice. No inference uses the particular first scale or the two-flux background of Margin 64–130. In particular the estimate on $Vw(x_s)$ there need not hold at this new scale.

Use the same stationary coefficient arrays and path choices on each pair. The collar, two-sided connected bounds, and rates are uniform over the families considered. For the finite-buffer statement fix the changed set $E$ in lattice units at the chosen mesh, then locality exponent $\alpha$, $0<\sigma<\alpha$ and finite reference bound $D_0$. Then choose the buffer radius, link tolerance, minimum side and floor. The radius can be enlarged and the tolerance reduced for rank transfer. The support for the detector may subsequently enlarge the minimum side. No uniformity as $a\downarrow0$, $D_0\uparrow\infty$ or $\sigma\uparrow\alpha$ is implied.

## 2. Clutching, rank and local limits

**Clutching.** Charge 7–13 and Chiral 5–7 give the two unmodified balls. In the regular frame $A=f g^{-1}dg$, $f=r^2/(r^2+\rho^2)$, $g=x/r$. The outer frame has $A=-(1-f)(dg)g^{-1}$, cut off only beyond the overlap. The identity $rf'=2f(1-f)$ fixes one duality in the core. The unwanted curvature has $L^2$ norm $O_R(\rho^2)$ on the fixed annuli and vanishes elsewhere. Choose orientation so that this component acts in the plus Weyl square. The two degrees add. In adjoint color the index is $-8$ in Words (5), so the occupied rank gains eight complex dimensions. Site identifications with a flat reference can jump at the chart boundary. Take them identical on the flat exterior and include every changed edge endpoint in $E$. One cannot assume a single frame with all links $1+O(a)$ across the transition. The extra holonomy surgery of Chiral 15–23 controls a potential in $L^4$ and supplies no such bad-curvature estimate.

**Rank transfer.** [Aoki et al., Theorems 3.7–3.8](https://www.math.nagoya-u.ac.jp/~shinichiroh/data/papers/MR5076866.pdf#page=32) are used on the fixed smooth torus with fixed physical mass $m>0$. Bridge 41–121 connects the dimensionless mass $am$ to 1 by the bound $s-60Fa^2\ge am/2$ on the entire intervening interval. This step matters. The index theorem alone does not allow substitution $m=1/a$. Flat spin twists leave the Wilson gap open. Bands 159–229 transfers rank on each lattice, and graph displacement preserves dimension.

For the local comparison do the walk truncation on the **mass-one Wilson kernel** $H$, before the band homotopy. For $g^2\le H^2\le\Lambda^2$, put $R=1-H^2/\Lambda^2$ and $q=1-g^2/\Lambda^2<1$. In the binomial expansion of the sign the trace norm of the difference of the two order-$j$ terms is at most
$$
 \Lambda^{-1}\|\Delta H\|_1(q^j+2j q^{j-1}),
$$
with the second term zero at $j=0$. This follows by telescoping $R^j$, using $\|\Delta R\|_1\le 2\|\Delta H\|_1/\Lambda$. A change of $k$ links costs $O(k)$ in trace norm. Truncate both trace differences with total error below $1/4$, possible at order $J=O(1+|\log a|)$ since $k=O(a^{-4})$. The physical reach $(2J+1)a$ fits in the margin. The remaining changed closed walks agree for identical local data, and at fixed mesh their finite sum varies by less than $1/4$ after decreasing the buffer tolerance. The integer rank differences coincide. This proves the increment. Neutral rank $6n^4$ and injectivity of its plus column are still inputs for general exteriors.

**Locality.** For the transported free involution, visiting a changed edge pays the sum of endpoint distances to $E$ from the path length. For Stationary 149–164,245–271 the anchor, endpoint path and curvature loops form a connected set of length $O(1+m)$, with winding labels of cost at least $n$. Absolute sums in both orders give the double weight after reducing the exponent. Only common coefficients permit this subtraction. To pass to a contour resolvent conjugate by $e^{\pm\alpha\min(d,H_*)}$, where $d$ is distance to the set and $H_*$ is a finite height. The two Schur sums change by $O(\alpha)$ uniformly in the height. Insert the doubly weighted difference between the two conjugated resolvents, integrate, then use the same argument for the graph inverse with lower bound 1. Send the height to infinity first on finitely supported tests. This works also for the displacement difference. At fixed mesh centered and periodic distances to $E$ differ by a bounded constant. In the mesh argument use the infinite-lattice estimate directly, avoiding a constant exponential in the lattice diameter of the balls.

For precision tending to infinity the buffer frames can be extended at the other sites. Extract symbol derivatives and finite path data on increasing finite sets. Exponential row and column tails give strong convergence on each fixed input, including after zero extension. For the sign, extend its values continuously across the spectral gap with value zero at the zero eigenvalue of the extension, or work with the projections on the boxes before extension. Box identities converge strongly to the identity. No limits of inverses of the plus compression have been taken. The limiting reference is free. The patch has plaquette error $O_A(a^2)$ and no winding terms. Every surviving graph row contains an ordinary curvature coordinate, hence has this same small factor after summation. The square defect in Bands 139–157 gives an $O_A(a^2)$ operator error on replacing the sign by its argument. Thus the graph projection differs from the transported free projection by $O_A(a^2)$, uniformly in the symbol cluster. This last estimate applies to the smooth limit, not to a whole finite rough exterior.

## 3. Mesh contradiction on the bundle

This is a separate contradiction over possible choices of observation mesh. It proves the required injectivity for all clusters at sufficiently small fixed $a$. Let $Pu=0$ for a nonzero plus vector on the infinite lattice. Let $\nabla_U$ stack the four unscaled differences. Multilinear interpolation of the nonnegative scalar $|u|$, followed by the four-dimensional homogeneous Sobolev inequality, gives $\|u\|_4\lesssim\|\nabla_Uu\|_2$. Indeed a fixed subcube controls each corner from below, each derivative uses parallel edges with bounded multiplicity, and the scalar edge difference is bounded by the transported one. Truncation extends the estimate from finite support to $\ell^2$.

Take a finite physical partition with compact supports inside larger smooth charts and one exterior cutoff equal to one at infinity, supported at positive distance from the balls. Choose a fixed cube $B_*$ enclosing all cutoff variations with margin $\delta$. For each cutoff the first kernel moment gives $Ca\|1_{B_*}u\|_2$ on interior input. For exterior input the commutator has only $O(a^{-4})$ possible output sites, separated by at least $\delta/a$ from that input. Hölder on the exponential kernel gives the additional $Ca^{-2}e^{-c\delta/a}\|u\|_4$. On any interior piece, extend the chosen vertex frame arbitrarily away from its larger chart. Short transports of length $l$ differ from the identity by $O(al)$ there, and paths leaving the chart have an exponentially small tail. Comparing the free plus bound $d_M\ge c\sum_\mu(2-2\cos p_\mu)$ with the local covariant differences now costs $Ca\|1_{B_*}u\|_2$. On the exterior piece use the exact flat frame and the double weight. The cost is $O(a^{-1}e^{-c\delta/a})\|u\|_4$ by shell counting. Sum after returning each estimate to the bundle metric and absorb the vanishing coefficient via Sobolev. This yields
$$
 \|\nabla_U u\|_2+\|u\|_4\le C a\|1_{B_*}u\|_2 .
$$

Scale the rightmost local norm to one. For the cell extension $a^{-2}u$, the physical $L^4$ norm and covariant difference quotient norm are $a^{-1}\|u\|_4$ and $a^{-1}\|\nabla_Uu\|_2$. On compact sets the site $\ell^2$ bound follows by Hölder. Smooth frames give local ordinary difference bounds. Multilinear interpolation on each compact subchart now has bounded $H^1$ norm and $O(a)$ error in local $L^2$ by edge telescoping. Apply Rellich on an exhaustion and use the $O(a)$ variation of smooth transition functions inside each cell. Fatou gives global $L^4$. The shrinking boundary layer of $B_*$ has vanishing squared mass by Hölder, so the limit retains local norm one. Samples 25–30 illustrates the interpolation step only.

For a smooth compact minus test sampled as $a^2 g$, Taylor expansion of the parallel pullback gives a second-order error in site $\ell^2$ bounded by $C_g a^2(1+|z|)^4$ for displacement $z$. This includes the square root of the count of sites in the enlarged support. Summing the uniform moments leaves the slope $\pm\Gamma\gamma^\mu\nabla_\mu/2$ after plus projection and division by $a$ (Bands 74–85). On enlarged compact sets the remaining $O(a)$ error pairs with bounded local mass. Outside, pair the exponentially small $\ell^{4/3}$ tail of the full kernel response with $\|u\|_4=O(a)$. Self-adjointness yields the weak plus Weyl equation for the limiting section $v$.

For compact $H^1$ sections, Weitzenböck and scalar Kato–Sobolev give
$\|D_+ f\|_2^2\ge(1-C S^2\|F_{\rm bad}\|_2)\|\nabla_A f\|_2^2$.
The earlier choice of $\rho$ makes the coefficient at least $1/2$. Apply this to $\chi_Rv$ with a scaled radial cutoff. The derivative error is bounded by $C R^{-1}\|v\|_{L^2(R<|x|<2R)}\le C'\|v\|_{L^4(R<|x|<2R)}\to0$. Sobolev forces $v=0$, a contradiction. No global $L^2$ compactness or uniform absolute spectral gap enters.

## 4. Which weight removes a threshold resonance?

Write $B=P_0 i_+$, $T=P_1 i_+$ with $i_+$ the inclusion, $A_i=i_+^*P_i i_+$, $L_0=A_0^{-1}B^*$ and $J=J_\alpha$. Subscripts on weights specify the spin space when necessary. From $\|J_{\sigma,+}L_0\|\le D_0$ and (3) of 29 one obtains
$$
 Y=J^{-1}(B-T)L_0,\qquad \|Y\|\le B_*D_0,\qquad B-T=JYB.
$$
The last equality holds on the box and after extension by zero. In contrast $L_0 B=I$ only on the box. The full-space projection $B L_0=P_0$ uses the neutral rank hypothesis. The adjoint of the weight assumption controls $L_0^*J_{\sigma,+}$. It gives no compactness of $L_0 J$.

Under $\|B_j x_j\|=1$, $T_j x_j\to0$, the differences $JY_jB_jx_j$ converge on a subsequence by finite truncation. Finite partial sums of the squared inverse-weighted limit prove the limit is $w=Jy$ with $\|y\|\le B_*D_0$. Then $B_jx_j\to w$, $\|w\|=1$, $P^f w=w$. With $b=P^fi_+$, $b^*b=dI$, the multiplier $d^{-1}b^*$ has norm $d^{-1/2}\lesssim |p|^{-1}$. Since $Jy\in\ell^1$, it gives $z\in\ell^2_+$ and $B_\infty z=P^f w=w$ by half rank off the origin. Thus $B_j(x_j-z)\to0$. The split above gives $\|T_j f\|\le(1+B_*D_0)\|B_j f\|$, so $T_\infty z=0$. Section 3 excludes this. Indexing by buffer precision as in 29 line 90 gives a single finite radius and tolerance.

An independent domain check for Audit 86 is useful. In the infinite free Fourier representation $J_+ d^{-1/2}$ extends to a Hilbert–Schmidt operator by the finite sum of $J_+^2$ and integrability of $1/d$. For a doubly localized change $\Delta=P-P^f$ the relative column
$$
 \mathcal T=b d^{-1/2}+\Delta i_+ d^{-1/2}
$$
is therefore a bounded extension from functions vanishing near zero. Its first summand is a fiber isometry and the second has image in $J\ell^2\subset\ell^1$. If $\mathcal T^*\mathcal T q=0$, then $\mathcal Tq=0$. Taking fiber norms bounds $|\widehat q|$ by the bounded Fourier transform of the second term. Hence $d^{-1/2}\widehat q\in L^2$ and gives an ordinary plus kernel vector, by approximation away from zero in the multiplier graph norm. This eliminates the scalar $|p|^{-2}$ threshold possibility for this relative operator. It does not assert absence of every distributional solution with other behavior at infinity.

## 5. Cartan endpoint and the frame of the unmatched test

Use constant Cartan links with adjoint shifts $\pm\theta$, $\theta_\mu=O(1/n)$ as in 29. Use the least distance $\delta_n$ to zero modulo $2\pi$ over all shifted all-AP grids. For a commuting constant field the undressed column has symbol $b_M$ on these grids. The difference from the stationary column is $O(e^{-cn})$ since only winding curvature slots survive. Uniformly, $c|p|\le\sqrt{d_M(p)}\le C|p|$ near zero by Sparse and Bands. Only boundedly many momenta lie inside $O(1/n)$ per color. Each larger dyadic annulus of radius $r$ costs at most $Cr^2$ in the normalized sum of $1/d_M$. Therefore the squared inverse row norms are bounded by $C(1+n^{-4}\delta_n^{-2})$ when $\delta_n>0$.

* For $\delta_n\ge c_0n^{-2}$ the bound is uniform. The undressed inverse and projection perturbation give the same left-weighted estimate for the stationary column. More explicitly, writing $B_f^\dagger$ for the Moore–Penrose inverse of the undressed column $B_f$, one has
  $$
   L_0-B_f^\dagger=L_0(B_f-B) B_f^\dagger+L_0(I-P_f),\qquad
   \|L_0(I-P_f)\|\le \|L_0\|\,\|P_0-P_f\|.
  $$
  Here $P_f=B_f B_f^\dagger$, $\|P_0-P_f\|=O(e^{-cn})$ and both inverse norms are $O(n^2)$. The latter bound follows from $\|B_f x\|\ge c\delta_n\|x\|$ and $\|B-B_f\|=O(e^{-cn})$. The entire inverse error is $O(n^4 e^{-cn})$.
* For $n^2\delta_n\to\infty$ the contribution of $|p|<t$ to a fixed inverse column's squared norm is at most $C(t^2+n^{-4}\delta_n^{-2})$. First take the upper limit in $n$, then send $t$ to zero. Off this ball smooth Fourier truncation gives strong column convergence on a symbol subsequence, since shifts are $O(1/n)$ and winding phases have unit modulus. Uniform column bounds and summable $J^2$ give Hilbert–Schmidt convergence after right localization. This includes the identity case.
* For $\delta_n\asymp n^{-2}$, a normalized resonant wave is weakly null on centered boxes. Some fixed local input along a subsequence has inverse coefficient of magnitude at least $c n^{-2}/\delta_n$ on that wave. Indeed the multiplier there has singular value $1/\sqrt{d_M}$ and an input site contributes the factor $n^{-2}$. A fixed spin-color basis element suffices by finite dimension and subselection. The inverse perturbation above is negligible. Strong precompactness of that column would force these pairings to vanish. The compact-source proof of §4 remains valid.
* If $n^2\delta_n\to0$, choose the minimizing unit plus wave $f_n$. Then $\|J_{\sigma,+}f_n\|\ge c_E n^{-2}$ and $\|B f_n\|\le C(\delta_n+e^{-cn})$. Either injectivity fails or the left-weighted bound diverges. This includes $n^{-3}$ and exact resonance. It disproves that sufficient condition alone. No collapse of the matched quotient follows. For sequences crossing regimes apply this test on subsequences.

**Clarification for 29 lines 101–109.** Do the raw AP calculation in the constant-link frame. Equivalently conjugate the wave, both fillings **and** the unmatched identity comparator together if moving holonomies to distant cuts. The raw AP wave in one frame cannot be reused unchanged after a site-dependent color rotation. With $\theta_1=\pi/n+n^{-3}$ and the other three $\pi/n$, the change of the column on this wave costs $O(n^{-2})$ by (3), whereas the identity denominator has squared norm $\ge c n^{-2}$. The unmatched squared quotient is $O(n^{-2})$. The identity lowest wave also excludes an absolute volume-independent bound. Ultrasoft 9–11 concerns the bare Wilson overlap. The estimates here use the smooth band and its winding correction.

## 6. Determinants and evidence

Write $J_+=J_{\alpha,+}$. Since $L_0 L_0^*=A_0^{-1}$,
$$
 \|J_+ A_0^{-1/2}\|_{\rm HS}
 \le \|J_{\alpha-\sigma,+}\|_{\rm HS} D_0 .
$$
Thus the trace norm of $A_0^{-1/2}(A_1-A_0)A_0^{-1/2}$ is bounded by $C_E=B_*D_0^2\|J_{\alpha-\sigma,+}\|_{\rm HS}^2$. The strict exponent slack is used here. The relative floor gives the bound $C_E\max(1,\gamma^{-1})$ on the absolute log determinant by the eigenvalue mean value estimate. Split the target orthonormal frame along the pure minus excess and its orthogonal complement. The top block has determinant modulus $\sqrt{\det A_1}$, compared with $\sqrt{\det A_0}$ for the neutral wedge. Multiply by the paired determinant on the excess. For displacements $C_i$ the double weight bounds $\|C_1-C_0\|_1$. The extra **log modulus** cost for unnormalized displaced wedges is at most
$$
 \tfrac12(\|C_0\|+\|C_1\|)\|C_1-C_0\|_1
$$
by integrating on the positive segment between $I+C_i^* C_i$. Include this factor exactly once. The scalar in the density is separate. In particular, with $h,m$ as in the bridge, the displaced bare ratio can use
$$
 b_*=(h^2/m)^4\exp\!\left[-\tfrac12 C_E\max(1,\gamma^{-1})
 -\tfrac12(\|C_0\|+\|C_1\|)\|C_1-C_0\|_1\right]
$$
with common upper bounds inserted in the exponent.

The checked Lean interfaces are Lift 29–44,135–202, Matched 24–34,84–153 and Capture 23–86. They cover the two abstract contradictions and sparse cutoff estimate. Geometry, symbol calculus, rank, actual family hypotheses and determinant algebra remain paper arguments.

The [comparison with four occupied rows](BRIDGE04.md) gives an additional sufficient criterion.
