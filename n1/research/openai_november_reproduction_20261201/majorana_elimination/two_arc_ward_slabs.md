# Time slabs carrying the two signs of the physical Ward integral

Wilson–Majorana B08, [Issue 107][issue], input [5f53f03c][input]. Use the November massive-QCD [Grassmann Schur identity][qcd] on disjoint time slabs and the chiral SU(5) [marked comparison][su5] with the original signed partition. The [open-event Ward zero][root] occurs inside both the action and spatial-gap cuts. Here we bound the contributions of individual histories to the unrestricted integral.

Write $N=3t$ for the thermal period, $\beta=4\log N$ for the gauge stiffness and $V=N^4$ for the number of sites. Use the [physical-clock Wronskian bound][clock] on the bare cap $|m|\le1/2592$ intersected with $-b/\beta\le m\le C_0/\beta$, for fixed $0<b<77/100$ and $C_0>0$. It includes $m=-12/(25\beta)$ eventually. In that bound $R=2\lfloor c_*\beta^{1/64}/2\rfloor$ with fixed sufficiently small $c_*>0$. Set the tested singular-value threshold to $\Lambda=1/\sqrt R$. In each of the two temporal arcs joining the original source to its sink, leave two slices clear at each end and tile greedily from the source end with slabs of
$$
 \ell=1+\left\lceil\frac{16\log N}{\log(1+\Lambda)}\right\rceil
$$
slices, leaving two free slices between successive slabs and dropping the final incomplete tile. This definition works for all three clocks $t,t\pm1$ by keeping the two endpoint neighborhoods about $0,t$ fixed. Each slab contains the entire spatial torus. Its Dirichlet matrix is the principal compression of the original Wilson operator $D_m$ to these fermion sites.

For any requested $D>0$, put
$$
 k=\left\lceil\frac{(D+24)N}{10 R\log N}\right\rceil .
$$
Keep a rooted history if on at least one of its arcs fewer than $k$ slabs have least Dirichlet singular value at least $\Lambda$. Each arc has at least $cN/(\sqrt R\log N)$ slabs eventually. Consequently at least a fraction $1-C_D/\sqrt R$ of the slabs on one arc in **each retained history** have a Dirichlet mode with singular value below $\Lambda$.

Let $F$ be the original undivided two-history kernel for either the Ward numerator $P$ or the denominator $\widehat\delta$, or their unit real contrast. Use the native source orders and independent translation averages of [the action estimate][action]. Insert the above indicator at the corresponding probe origin in each history before averaging, obtaining $F_{\rm retained}$. Write $F_+=\max(F,0)$ and $F_-=\max(-F,0)$. With $Z_m$ the original signed partition, $E_1,E_2$ the two Wilson actions, and $\mathcal W(t)$ the original positive current Wronskian matrix, for each sign and all sufficiently large admitted periods,
$$
 \frac{\displaystyle\int
    |F_\pm-(F_{\rm retained})_\pm|e^{-\beta(E_1+E_2)}\,dU_1\,dU_2}
      {Z_m^2\,\lambda_{\min}(\mathcal W(t))}
 \le e^{-DN/R}.                                                    \tag{1}
$$
One can instead retain whole histories with at least one qualifying probe origin, multiplying the original averaged kernel by the two history indicators. The same estimate holds. Which sign carries more integrated weight on the retained histories remains open.

## Eliminating time slabs at fixed links

Write $A=CD_m$ for the physical skew matrix, with $C$ the sitewise unitary charge matrix. Consider a slab whose Dirichlet singular floor is $\Lambda$. On the slab multiply slice $h$ by $e^{\zeta h}$, using the consecutive slice coordinate after opening its ends. Only the two temporal hops change. They act on complementary orthogonal temporal spin projections, commute with the link transports on these spin spaces, and the compressed shifts have norm at most one. The change has norm at most $e^\zeta-1$, including an interior antiperiodic seam. Choose $\zeta=\log(1+(1-1/N)\Lambda)$. The conjugated inverse has norm at most $N/\Lambda$. Both directions of conjugation therefore bound either end-to-end inverse block by $(N/\Lambda)e^{-\zeta(\ell-1)}$. Also $\log(1+\Lambda)-\zeta\le 2/N$ for $N\ge2$.

Eliminate any selected slabs simultaneously. They share no nearest-neighbor edges. For one slab with site set $I$, the additional Schur block from its left to its right neighboring slice is $-A_{L I} A_{II}^{-1}A_{I R}$. Add the opposite block and its negative transpose on the **retained** slices of the original full matrix. Call this skew update $B_I$. The corresponding Schur transmission then vanishes. Its paired singular values have sum at most
$$
 \sum_{\substack{j\\\mathrm{skew\ singular\ pairs}}}s_j(B_I)
 \le C N^3 (N/\Lambda)e^{-\zeta(\ell-1)}.                         \tag{2}
$$
Indeed each exterior temporal hop has norm at most one and each bordering slice has $12N^3$ fermion coordinates. The other Schur blocks can be arbitrary.

If at least one selected slab on each arc has its transmission cancelled, the retained skew form splits into disconnected components. Each consists of whole slices and has even dimension. In every two-leg term the probe and sink lie in different components. The integral of one Grassmann generator against an even Gaussian on an even-dimensional component is zero. This proves exact vanishing of the full cross cofactor by Schur factorization, including at a singular exterior matrix. All original electric and magnetic leaves remain functions of the same gauge links. Only the two fermion pins have to lie outside the slabs.

## Products of transmissions in the original vacuum units

For a pair of pins let $f(A)$ denote its undivided cofactor divided by $\operatorname{Pf}C$. Use the original clipping threshold $a=\max(c_b/\beta,m)$ and $H_a=\prod_{j\;\mathrm{skew\ singular\ pairs}}\max(a,\sigma_j(A))$ of [the angular comparison][clip]. For $2j+2$ ordered rows the cofactor is bounded by $H_a a^{-j-1}$ times the product of the row norms. This follows by skew singular decomposition and the norm of the complementary exterior power, also at zeros. The original sheet normalizations keep the two endpoint norms bounded in every term of a Ward row. The slab test is spatial-translation invariant, so the equal factors $N^{-3/2}$ at the two spatial sheets remain valid.

For each slab $I$ let $C_I f(A)=f(A+B_I)$ with the increments held fixed. These evaluation shifts commute. For a set $S$ of slabs use $\Delta_S=\prod_{I\in S}(1-C_I)$. If $S_1,S_2$ are the selected slabs on the two arcs, the preceding parity identity gives exactly
$$
 f(A)=(\Delta_{S_1}+\Delta_{S_2}-\Delta_{S_1}\Delta_{S_2})f(A).
$$
In fact every term of $(1-\Delta_{S_1})(1-\Delta_{S_2})f$ cancels a nonempty set of transmissions on both arcs. Expand each $B_I$ into its skew singular pairs. A simple rank-two skew update contributes at most one pair of additional unit rows in the Pfaffian expansion, with coefficient its singular value. In $\Delta_S f$ at least one pair from each $I\in S$ must occur. Thus for unit pins
$$
 |\Delta_S f(A)|\le\frac{H_a}{a}
   \prod_{I\in S}
   \left[\exp\!\left(\frac{1}{a}
          \sum_{j\;\mathrm{skew\ singular\ pairs}}s_j(B_I)\right)-1\right].
                                                                    \tag{3}
$$
Nonorthogonality between rows from different slabs only decreases the row-volume bound. There is a single factor $H_a$ for the entire history.

With the stipulated $\ell$, (2) divided by $a$ is at most $Ce^2N^{-12}/(a\Lambda)$. Since $1/(a\Lambda)\le C_b\beta\sqrt R$, each bracket in (3) is at most $N^{-10}$ eventually. If the history fails the retention test, take $k$ slabs on each arc. The entire rooted Ward row has absolute value at most $3C(H_a/a)N^{-10k}$. On any other history it is bounded by $CH_a/a$. Both estimates include centered differences, both spin traces and the original clovers. Expanding the determinant into its two independent histories, applying the triangle inequality through the origin averages, and using $\int e^{-\beta E}H_a/Z_m\le2$ eventually gives
$$
 \frac{1}{Z_m^2}\int |F-F_{\rm retained}|e^{-\beta(E_1+E_2)}\,dU_1\,dU_2
 \le C a^{-2}N^{-10k}.
$$
The maps $x\mapsto x_\pm$ are $1$-Lipschitz. For the whole-history version, a history with no qualifying origin has the small bound at every origin. Finally the [physical Wronskian][clock] obeys $\lambda_{\min}\mathcal W(t)\ge c(4/\beta)^2 R^{-17}e^{-64(t-R)/R}$. Since $24>64/3$, division gives (1).

## Transmission through a slab with small singular values

In (3) the test can be imposed on the actual Schur block, also on a slab with a small singular value. Count a slab when $A_{II}$ is invertible and
$$
 \exp\!\left(a^{-1}\sum_{j\;\mathrm{skew\ singular\ pairs}}s_j(B_I)\right)-1
 \le N^{-10}.
$$
Every slab previously counted passes eventually. The identical estimate (1) holds for the resulting smaller retained set. On one arc of each retained history at least $1-C_D/\sqrt R$ of the slabs therefore have **actual boundary transmission** with sum of singular values greater than $a\log(1+N^{-10})$. The sum here counts the ordinary singular values of the left-to-right Schur block once. Those equal the paired singular values of its skew update. This tests whether the original temporal Wilson projectors transmit an insertion across the slab.

The possible singular Dirichlet blocks can be dropped as a Haar-null set at every real cap mass. At identity links, spatial Fourier transformation decomposes the open slab into recurrences with $B=1+m+\sum_{i\;\mathrm{spatial\ axes}}(1-\cos p_i)>0$. The [positive transfer matrix][root] sends $(x_{h-1},y_h)$ to $(x_h,y_{h+1})$. Open boundaries prescribe $x_0=y_{\ell+1}=0$, and the lower-right block of the strictly positive matrix $T^\ell$ is strictly positive. The only homogeneous solution is zero. The Dirichlet determinant is real analytic on the connected link manifold and nonzero at identity. A finite union over slabs and translations at fixed period remains null.

The retained transmission test has a quantitative probability under the physical absolute Pfaffian. The original temporal-spin mass readings $p_\pm(t)=(c_2(t)\pm c_1(t))/2$ are positive and each exceeds $c(4/\beta)\Gamma^4 e^{-CN\Gamma}$ with $\Gamma=\beta^{-1/32}+\max(m,0)$ on this strip. [Physical spin bound][spin] For a fixed origin consider its undivided spin reading divided by $H_a$. Its absolute value is at most $C/a$. Its mean under the probability proportional to $H_a e^{-\beta E}$ is $p_\pm(t)Z_m/Z_{\rm clip}\ge p_\pm(t)/2$. Removing the histories counted on both arcs costs at most $C a^{-1}N^{-10k}$ in this mean. Since $\Gamma R\to0$, this is below $p_\pm(t)/8$ eventually. On the retained event where the clipped reading is at least $p_\pm(t)/8$, the clipped probability is therefore at least $c a p_\pm(t)$. The [physical inverse-moment bound][inverse] gives actual absolute-Pfaffian probability at least
$$
 c_{b,z}\,[a p_\pm(t)]^{1+1/z},\qquad 0<z<1/4 ,
$$
for each spin separately. The original Pfaffian orientation is included in the undivided reading.

## Global kinetic modes on the retained histories

On a retained arc take the low right singular subspace from one singular pair of each soft slab. Each subspace has dimension two because $CD_m$ compressed to that slab is skew and $C$ is unitary. For any unit vector in it, extend by zero to the full torus. Its expectation of the covariant Wilson half-Laplacian $\operatorname{Re}D_0$ is at most $\Lambda-m$ by the real part of the Dirichlet quadratic form. That form contains half the squared norm on each end slice from the edges to the zero extension, in addition to nonnegative interior terms. The two temporal hops therefore add at most $2(\Lambda-m)$ to the squared norm of the Dirichlet image. Images of different subspaces under $D_m$ have disjoint time support because of the two free slices. Min–max gives at least one global singular pair at or below $\sqrt{\Lambda^2+2(\Lambda-m)}$ per soft slab. For $\operatorname{Re}D_0$, the spin components have identical kinetic operators. A nonzero spin component with normalized energy at most $\Lambda-m$ exists by the weighted average. Its four independent spin copies give four eigenvalues at or below $\Lambda-m$ per soft slab by min–max. These bounds exhibit temporally disjoint trial subspaces along a single arc. The [energy-conditioned counting bound][weyl] already counts global modes without this support information.

One may use just these necessary global count bounds as a translation-invariant test on the gauge history. Failure implies that every origin fails the slab test. The same positive- and negative-part estimate (1) therefore holds after deleting those histories from the original averaged kernel.

## What follows from the gauge action alone

There is a stronger mode count on both arcs without the Schur transmission condition. Write $q_p$ for the fundamental half-trace of a face and $Q$ for the sum of $1-|q_p|$ over all faces. The [action estimate][action] permits deleting $Q>A V/\beta$ at a cost below $e^{-DV}$ in original $Z_m^2$ units for both signs of the undivided contrast, on the full bare mass cap, if $A$ is chosen sufficiently large. Indeed $Q\le E$, the bare coefficient is bounded by $e^{CV}$, and extracting the half-stiffness Wilson weight bounds the absolute deleted integral by $e^{(C-A/2)V}Z_m^2$.

On an open four-dimensional box of side $L$, let $Q_{\rm box}$ be the sum on its internal faces. There is a gauge with
$$
 \sum_{e\;\mathrm{internal\ bonds}}\|I-\operatorname{Ad} U_e\|^2
 \le C L^2 Q_{\rm box}.
$$
To see this, average the coordinate-ordered tree gauge over a uniformly chosen root in the box. Comparing the paths to the endpoints of an $i$-bond uses at most $4L$ faces, obtained by moving its $i$-step across the subsequent coordinate segments. For a fixed $(i,j)$ face with $i<j$, the endpoint coordinates before $j$ are fixed up to bounded edge offsets. There are at most $L$ choices along $j$. Each coordinate after $j$ is free at the endpoint but pinned at the root by that face. Averaging over the root cancels its factor $L$. Thus each face enters at most $CL$ strips in expectation. Cauchy–Schwarz on each strip and $\|I-\operatorname{Ad} U_p\|^2=4(1-q_p^2)\le8(1-|q_p|)$ give the bound.

Use a normalized product tent supported one site inside the box, with supremum at most $C/L^2$ and each free shift difference of counting norm at most $C/L$. Multiply by any unit constant spin-color vector in that frame and extend by zero. Every covariant shift difference then has norm at most $C(1+\sqrt{Q_{\rm box}})/L$. On $Q_{\rm box}\le1$, the Wilson stencil and its quadratic form bound $\|D_0\psi\|\le C/L$ and $\langle\psi,\operatorname{Re}D_0\psi\rangle\le C/L^2$. Hence on all twelve trial directions at every bare cap mass,
$$
 \|D_m\psi\|^2=m^2+2m\langle\psi,\operatorname{Re}D_0\psi\rangle
                       +\|D_0\psi\|^2\le m^2+C/L^2 .
$$
The open box frame absorbs any thermal seam crossing. Choose $L=\lceil C_*/\Lambda\rceil$ with $C_*$ sufficiently large. Pack disjoint boxes in each slab. There are at least $cN^3\ell/L^4$ boxes per slab eventually. The one-site collars keep their images disjoint. If fewer than half a slab's boxes pass, that slab costs at least $cN^3\ell/L^4$ in $Q$. On $Q\le A V/\beta$ the fraction of such slabs on **each** macroscopic arc is at most $C_A/(\beta\Lambda^4)$. On all other slabs each passing box supplies twelve orthogonal spin-color trial directions at squared singular threshold $m^2+\Lambda^2$ and kinetic threshold $\Lambda^2$, with disjoint images between boxes. This localizes the [global Wilson spectral count][count] to separate spacetime boxes. Neither a low local mode nor its multiplicity ensures a nonzero left-to-right Schur transmission. The transmission test above controls that additional feature in the physical marked integral.

[Exact finite replay](check_two_arc_ward_slabs.py). Run `python3 -IB check_two_arc_ward_slabs.py` in this directory. It evaluates all 16 possible cuts on each of three rational antiperiodic rings. One full matrix is singular and has a nonzero cross cofactor. The period-uniform estimate is the argument above.

Li Botao, human operator. OpenAI Codex calculation. Distinct internal OpenAI Codex review by `transfer_review` checked the skew cancellation, supplied the multi-slab product argument, checked the Wronskian exponent and global multiplicities, and supplied the localized action comparison.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5f53f03c48aeb19a0403ef760bc2b46a4ef9ca71
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[root]: ward_mass_inside_action_and_gap.md
[clock]: physical_clock_signed_low_overlap.md
[action]: ward_low_action_excision.md
[clip]: all_period_clipped_normalization.md
[weyl]: absolute_ward_contrast_pressure.md
[spin]: full_spatial_physical_clock.md
[inverse]: angular_physical_inverse_moments.md
[count]: wilson_spectral_edge_count.md
