# One interacting scale history for each compact simply connected simple group

This transfers the **unmarked** one-gluino recursion underlying #305. Among other things, this gives a logarithmic interacting choice of bare parameters for $SU(3)$, the higher classical groups with simply connected global form, and $G_2,F_4,E_6,E_7,E_8$. Its analytic status is the same as the estimates it uses. In particular this step gives neither convergence of the normalized physical correlations nor their nontriviality. The light-squark problem is different.

## 1. Theorem

Use [Start](simple_start.md) including its hypotheses, inputs, notation and caps. We cite the following further proofs at that same revision.

| Name | Estimate or construction |
|---|---|
| History | [stationary graph and scalar (1)–(2)](../overlap_occupied_stationary_dec24.md), [increasing-order construction sections 1–5](../overlap_schedule_stationary_dec26.md) |
| Screening | [two-phase response (1)–(8)](../overlap_occupied_screening_dec24.md) and [four signs, section 5](../overlap_order_kernels_dec26.md) |
| Step | [parameter choices (1)–(4), integration (5)–(8), simultaneous fit (9)–(10)](../overlap_schedule_step_dec26.md) |
| Integrated terms | [power, moment and profile estimates sections 1–6](../overlap_order_integration_dec26.md), [low orders and subtractions (1)–(8)](../overlap_order_normalization_dec26.md) |
| Readings | [normalizations of the actual polynomial](../overlap_occupied_readings_dec24.md), [two shifts (2)–(7)](../overlap_occupied_reset_dec24.md), [the gauge condition (2)](../overlap_occupied_trajectory_dec24.md) |

We use the proofs as estimates on their specified kernels, normed arrays and signed tensors. In particular we use the full Wilson stationary, integration and indicator estimates from November sections 7–16, the occupied two-band comparison, the ordered contractions, the Gaussian marginal and absolute connected sums of Start. We give the checks that allow their use with changed color. No identification with the physical trajectory of a different group is assumed.

Write
$$
    B_g=\frac{11{\cal C}}{24\pi^2},\qquad B_f=\frac{{\cal C}}{12\pi^2},
    \qquad B=B_g-B_f=\frac{3{\cal C}}{8\pi^2},
    \qquad {\cal C}=\frac{2l h^\vee}{\ell_L}.                       \tag{1}
$$
For sufficiently large $x$ there are a spacing $a_0=1/n_0$, $n_0$ equal to 32 times a power of three, and successive blocking ratios $L_s$ powers of three with nondecreasing smoothing orders $J_s$ tending to infinity as in Step. Take $a_s=a_0/M_{0,s}$, $M_{i,t}=\prod_{i<j\le t}L_j$. Use **the same** spacings for periods $3^i$ in physical units, with $n_s=3^i/a_s$ sites per direction. Use any finite top $N\ge1$. Define
$$
  x_s=x+B_g\log M_{0,s},\qquad Z(v)=1+\log v,\qquad
  S_v=\exp((\log\log v)^2),\qquad
  d_s=(\log x_s)^{1/100}/S_{x_s} .
$$

**Conditional result.** At each period and depth one can impose the following three conditions with a common real terminal parameter $x+\delta$ outside a null set in $|\delta|<x/(8Z(x)^{30})$.

1. The gauge reading of Readings on the projected terminal line, with the stationary $I_0$ and gauge loop removed, is $x+\delta$. The reading uses a unit color in $(\, ,\,)_0$.
2. The finite-frequency wave reading (4) below of the correction vanishes. The additional wave factors are in the auxiliary compression, with unchanged vacuum substitution. The full occupied polynomial at the first level is the physical one.
3. The bare mass is zero. Use the **separated local** reading of [the mass calculation](simple_ward.md) on a fixed sufficiently small bump. Its determinant does not vanish, its value is zero and its derivative with respect to the bare gluino mass is nonzero.

These conditions coexist with exact consecutive integration in the domains of Step (5) for every level, including the original collar and the full regular and exceptional output. They give a strictly increasing real analytic bare Wilson coefficient, with
$$
    \frac{398}{399}\le\partial_\delta\beta_{\rm bare}
                     \le\frac{400}{399},\qquad
   \left|\beta_t-\beta_i-B\log M_{i,t}\right|
     \le C(1+(\log x_t)^{1/100})+\sum_{s=i}^{t-1}d_s,               \tag{2}
$$
where $\beta_0=x+\delta$, $\beta_{\rm bare}=\beta_N-2\kappa_w$ and $0\le i<t\le N$ in the scale inequality. Here $i$ in an interval just labels a level. In particular
$$
 \lim_{N\to\infty}\frac{g_0^{-2}}{\log(a_0/a_N)}
       =\frac{3 h^\vee}{8\pi^2\ell_L}.                             \tag{3}
$$
The slope holds uniformly over the periods in this statement. Neither the bare parameter at fixed depth nor the first few integrated coefficients are asserted independent of the period. In basic units $g_{\rm basic}=g_0/\sqrt{\ell_L}$, (3) has conventional coefficient $3h^\vee$ in the $g^3/(16\pi^2)$ beta function. This is an asymptotic statement about the fit, without differentiating a lattice sequence. For $SU(2)$ with its defining link, $\mathcal C=8$ and $B=3/\pi^2$. For defining $SU(3)$ the corresponding numbers are $18$ and $27/(4\pi^2)$. All estimates refer to fixed color, with constants permitted to depend on the group, link, collar and the finite orders specified before delay.

## 2. The two possible short moments

Work at the actual fermion and gauge frequencies $q_f=\pi/Q_s,\ q_g=2\pi/Q_s$ with $Q_s=32\cdot3^{k(J_s)}\le n_s$ and $2\pi/Q_s\le e^{-L(J_s)}$. Choose these as in Step (2), so $n_s/Q_s$ is odd. Denote one distinguished axis by $0$ for the momentum calculation, $e=(1,1,1,1)$ and $T_\mu=(i/2)P_+\gamma_\mu P_-$. At the flat link let $P_E(p)$ be the translated, projected two-leg symbol in particle–hole order of Lifts. The new wave reading is
$$
      W_{q_f}^{\chi}(E)=\frac{2}{d}\operatorname{Tr}
           \left[(T_0^\dagger\otimes1)
            \frac{P_E(q_f e)-P_E(-q_f e)}{2q_f}\right].             \tag{4}
$$
The trace is over spin and color. In short supports use the full lifted spin and path convention, with tie averages and summed anchor before projection. By Start (3) no unmarked same-type pair can occur, even by contraction from higher degrees or from a comparison of different ranks. The complex adjoint of a compact simple algebra is irreducible since a subrepresentation is an ideal in its complex simple algebra. Thus every color intertwiner on two slots is scalar. A one-slot invariant and an invariant linear form on color both vanish.

The spin block at zero is a vector spanned by $T_\mu$, since $P(0)=P_-$ for the output band and the four Hilbert–Schmidt inner products are $\delta_{\mu\nu}/2$. Pair flips kill a constant vector. Differentiation of the projection at that zero leaves the same spin block, and signed rotations make its derivative $T_\mu\otimes J_<1_d$. Quaternionic reality makes $J_<$ real. Formula (4) has leading response $(2/d)d/2=1$ on this derivative. In particular the color count on an $SU(3)$ link is eight. For the zero-slot Hessian at identity a gauge gradient in either position gives zero by gauge invariance and absence of the first differential. Hence on affine tests it factors through the constant curls on the lifted support. The only invariant color form is the metric and reflections kill the off-plane coefficients. Permutations equate the six diagonal values. This proves that the two normalizations suffice. Possible symmetric invariants on **three** adjoints do not furnish another kinetic tensor.


## 3. Stationary increments

At fixed order use the gauge price (1) of Start, satisfying November section 3.1. Apply Theorems 8.1 and 9.1 to the Wilson history of Definition 3.1. The initial loop is zero, the initial Taylor germ through degree four is Wilson, and the unscaled collar is the correction in Start (4). Use the same prescribed path widths, with constants for this $G,L$. Theorem 9.1 gives the gauge-loop update $C_j L_s^4+C_j L_s^{-2}\Upsilon$ with kinetic term $-B_g\log L_s+O_j(1)$ in the period limit. A bounded error per step alone is inadequate for (2).

The stationary spin displacement and scalar have the same roots and curvature expansion as History. At degree $k=1,2$ the term depending on the incoming graph of that degree is the two flat ends applied to this graph on the linear stationary pullback of each curvature. Both one-particle ends are color identities at flat links. The gauge response of one curl is $C_j/L_s^2$, with the same moments as in Theorem 8.1. On a free row the reverse sum on one end and the ordinary sum on the other produce $C_j L_s^{5/2-3/2}=C_j L_s$. This gives $C_j L_s^{1-2k}$ before the length and moment estimates of History. On the scalar Hessian the affine metric part is removed by section 2 and the remaining zero-momentum zero gains the same length difference as there. In detail the two pulled curls pay $L_s^{-4}$ against the $L_s^4$ roots and a moment on a difference of arguments gives an additional $L_s^{-1}$. For large distances use the extra input moment as in History section 2. Every trace is over a fixed number of spin and color components or is anchored with the path sum at one site. No color multiplicity depends on the blocking ratio. The lower-degree forcing, paired inverse, gradient lift and gap bounds of the **compressed Gram matrices** are those of Start. They cost finite constants after fixing each neighboring pair of ratios. The rate recovery on constant stretches and at the two possible transitions now applies as in History sections 2–3. In particular it allows arbitrarily many changes of index above the current step. Keep the periodic germ in the centers and the actual signs on the paths. For winding paths the smaller length rate gives the same $e^{-n_s^{3/4}}$ error after delay, absorbing a change of finite color constant. This sets up the two traces in the interval argument.

For a real unit $X$ in $(\, ,\,)_0$, let $T=-i\operatorname{ad} X$. The spin Hessian of the physical line uses just **one** Gram logarithm with factor $1/2$ by the rectangular determinant. On the all-antiperiodic mesh at $q=2\pi/n_s$ take $p_*=(q/2)e$. A gauge change at $q e_1$ on this mesh yields
$$
   (1-e^{iq})V(qe_1,p_*)=(1\otimes iT)A_0(p_*)
                                 -A_0(p_*+qe_1)(1\otimes iT),
$$
where $A_0(p)=(i/2)P_+\slashed p\otimes1+O(|p|^2)$ is the compression of Screening. Consequently the first vertex is $(i/2)P_+\gamma_1\otimes T+O_j(|p|+q)$, with the derivative bounds of Screening from the stationary strips. The normalized even transverse difference of the principal two-inverse term is
$$
 \frac{\operatorname{tr}T^2}{|p|^4}
     \left(16\omega_1^2\omega_0^2-16\omega_1^4+8\omega_1^2\right),
                    \qquad \omega=p/|p| .
$$
Here $\operatorname{tr}T^2={\cal C}$. The spherical mean of the bracket is $16/24-16/8+8/4=2/3$. Multiplication by $2\pi^2/(2\pi)^4$ gives $B_f$. The two-inverse remainders cost $C'_j(r^{-3}+qr^{-5})$ on $r\ge3q$, the other trace $C'_j r^{-2}$. The omitted ball has bounded total cost since shifted spin momenta stay at least $q$ from the pole. Thus for the normalized screening response $J_s^f$ of History (5),
$$
 |J_s^f-B_f\log n_s|\le C'_j,\qquad
 |J_s^f+u_{f,s}-J_{s+1}^f|\le C'_j(1+\log n_s)/n_s .              \tag{5}
$$
For the second bound the same stationary graph is used on **both** sides of the actual step. The linear wave amplitude $1/L_{s+1}+O_j(q)$, cancellation of distinct aliases under the two phases and the nonprincipal amplitude $O_j(q^{J_{s+1}})$ are unchanged. The number of eigenvalues of $T$ merely enters the trace, with the error constants allowed to use its norm.

For the gauge Hessian the cut determinant difference of History (6), using November section 9.6 and (122.7) in its two-level elimination, reads
$$
   u_{g,s}+B_g\log L_{s+1}
        =\lim_{p\downarrow0}
             \big(H_{s+1}(p)-H_s(L_{s+1}p)\big),\qquad
                   \sup_{0<p\le1}|H_s(p)|\le C'_j .               \tag{6}
$$
Indeed the angular trace is $(2\pi^2/(2\pi)^4)4{\cal C}(1/4-4/24-1)=-B_g$. The gradient, alias and loop cancellation in that proof require only the unit metric at zero, stationary matching through fourth order and the zero quadratic response of the two loop remainders supplied by Theorems 8.1 and 9.1. The cut is in momentum, independent of color.

Choose the plateaus with all endpoint constants in (5)–(6) bounded by $C(1+(\log x_s)^{1/100})$, and the second error of (5) at most $n_s^{-1/2}$, as in History section 5. Sum the second inequality of (5), using the first only at the endpoints. In (6) start the cut at $p$ on level $t$ and multiply it by $M_{s,t}$ on level $s$. Sum the identities before sending $p$ to zero. The cumulative error is bounded by the two endpoint constants plus $n_i^{-1/2}/(1-3^{-1/2})$. Hence the stationary centers
$$
        c_0=x,\qquad c_{s+1}=c_s-u_{g,s}-u_{f,s}
$$
satisfy (2) without the $d_s$ sum. The ratio $B/B_g=9/11$ gives $3x_s/4\le c_s\le3x_s/2$ after increasing $x$. The comparison band is therefore exactly the one required by Step.


## 4. The integrated estimates with color indices

The norm constants below are of two kinds. $C_j$ can be set before the ratio of a given index and $C'_j$ after the finite choices there. Both can depend on (1) of Start. Write $R=L_{s+1}$, $j=J_{s+1}$, $y=x_{s+1}$, $\varepsilon=y^{-1/2}$, $b_s=\lceil(\log x_s)^2\rceil$, $t_s=x_s^{-1/2}S_{x_s}$ and $w_s=\varepsilon t_s$. In this section $R$ denotes the ratio, with $J_s+1$ the derivative order. Use the full norms of Integrated terms with $J_s-2$ distance powers and $J_s+1$ derivatives on regular terms. In particular a regular coefficient with $k$ slots costs its derivative supremum in directions of size $t_s(1+\text{distance})^{J_s-2}$ times $h_s^k$, that same position power at the farthest slot and the exponential of the connected cover number of its reads. Use the sum per anchor. In the packing use the hit sum in **value** with all assignments present. The short gauge and two-leg moments are the ones of section 2 at the cutoff $\lceil L(J_s)^{1/3}\rceil$ on the same arrays.

Here is a check of color dependence at unbounded orders of the integrated expansion. Fixed-length trace calculations alone would not justify this step.

* For each input extend the spin and color lists to $4d$ coordinates per site, before reducing repetitions. Distinct slots in a signed monomial remain distinct, and there are still at most two copies in the ordered comparison and input lists at a coordinate, by Comparison. Include sums over spin and color in the weighted row and column bounds for an end or a contraction. They change these bounds by constants depending on $d$. No sum over **free** color labels is made again after the coefficient norm is taken. For example on $k$ uncontracted slots the absolute sum of the tensor of their outputs is at most $(C_j R^{-3/2})^k$ times its input sum. In a contraction expansion at distinct labels use $b_R$ bounding the two weighted sums of the kernel with these new indices. The choice sum for the next collapsed pair is bounded by $b_R$ from its fixed first end, equivalently one can put temporary weight $\sqrt{b_R}$ per collapsed label, using the two assigned lists in Comparison. The placement of which labels survive costs at most a fixed factor per label. This is precisely the estimate of Integrated terms section 4, since the repeated-coordinate reduction and the send and acceptance tests depend on equality of indices, not their cardinality. Ordered reductions of arbitrary products on the change list are made **before** this estimate. Otherwise a factorial from repeated hits could invalidate it. A separate bound on an entire set of changed sites of size $k'$ may now cost $\exp(C_{R,G}h^2 k')$ by Comparison (3), with $h=h_{s+1}$. That term is paid from the flag gain at fixed ratio and slot weight. The neutral projection has norm one.
* Choose the ratios paying all fixed factors per open slot and all leading $C_j/R$ coefficients below. Choose the $h_s$ as in Step (1) after the ratios, including $b_R/h^2\le R^{-j-3}$ and the constants for both neighbors. Use $h$ on both ends before reducing to $h_s$. The cover of an input of size $n$ with attached length $u$ and $k$ slots is bounded by $C_j(n/R+u/b_s+1+k)$ in the new units. This is geometric and includes the two inspection radii of Start, below their cover scales after delay. Use smaller rate on the lengths, the open and contracted gains on the slots and the unused cover weight on $n$. Differentiating through a fixed order affects at most that many factors. Its polynomial losses in $k,n,u$ are absorbed in the same reserves with fixed-ratio constants. All bounds hold on both transitions $J_s=j,j-1$, since no higher input derivative or position order is requested.
* For a component keep **all** hard arguments fixed in Haar variables, including the inspection lists and instruction tests of Start, when differentiating on its regular domain. After the unused Gaussian coordinates are integrated use the joint marginal on the union $I$ of the retained lists, with real covariance $y C[I,I]/\operatorname{Re}\beta$ for the absolute comparison and complex covariance $y C[I,I]/\beta$ for the integrals. Here $C$ means the Gaussian covariance in Norms. The relative absolute factor is at most $\exp(9d_I/Z(y)^{60})$ in the trial band, by the determinant of the complex Gaussian on its $d_I$ real coordinates. Now $d_I\le C'_{j,G}(1+b_{s+1})^4$ times the size of the component including its seeds. This changes only the fixed constant in the log cost. In particular there is no copy of that cost per differentiated kernel or per site of the whole torus. The score derivatives are polynomials of degree at most twice the number of derivatives, with the same coordinate count. The estimates on the marginal with held hard entries and crossing Gram rows in Norms use just this bound and the real covariance inequalities of November sections 10–12. No positivity of a fermionic packing coefficient is used.
* In both connected sums the factor for $q$ children of a vertex of cover $n$ is bounded by $(2b+1)^{4q}n^q$ **after** these coordinate sums. The spare $e^{-n}$ leaves $q!$, absorbed by ordering the children. Consequently the convergence criterion is still $4(2b+1)^4$ times the increased one-hit majorant less than one. The proof of Integrated terms (7) with the original placements therefore gives the exceptional error $C'_j e^{-c'_j S_y^2}$, the nonprincipal contribution $p_s\varepsilon\eta$ from a regular input of size $\eta\le16w_s$, and $p_s\varepsilon^3$ beyond the two specified cumulants with no regular input. Here $p_s=C'_j(1+b_{s+1}+S_y)^{C'_j}$ may increase a fixed number of times at that index. This use includes the enlargements for both connected sums and the signed profile differences. All position changes in the order estimates precede the hit sum. The larger exponential constant on changed sites costs at most $C'_j(1+b_{s+1})^{C'_j}$ **in the logarithm per flag**, against $c'_j S_y^2$.
* On the one-occurrence principal term the geometric and slot estimates are strengthened by the short zeros. The zero-slot argument of November (13.12)–(13.13) and Integrated terms section 5 uses the constant and the affine Hessian, with no linear invariant. For two slots section 2 gives the projected constant and first derivative zeros. After insertion of the actual flat projections, the second differences of the two ends gain $R^{-2}$ above $R^4 R^{-3}$ in the anchored sum. For a separation $r\le R$ this costs $C_j(1+r)^2/R$, for larger $r$ use $R(1+r/R)^{J_s-2}\le C_j(1+r)^{J_s-2}/R$. Curvature terms have the added $R^{-2}$, with the gradient removed by the gauge identity. Terms with four or more open ends already have $R^{4-6}$ or better. Long terms, collapsed pairs and the small weak-factor errors have the bounds of Integrated terms sections 5–6, with pre-ratio constants for the leading power. These arguments use no classification of higher color tensors. They give $C_j\eta/R$ including the old roots.

The last important estimate with no old regular input concerns the two cumulants. Let $W_i$ be the first two link terms of the occupied difference in the common slice of Integrated terms and $R_3$ the positive-action cubic. In addition to the gauge terms of November sections 14–15 the expression to match is
$$
    \mathbb E(W_1+W_2)-\beta\operatorname{Cov}(W_1,R_3)
                          +\tfrac12\operatorname{Cov}(W_1,W_1) .
$$
Pairing removes two degrees per inverse power of $\beta$, with no conjugation in a covariance. At power $r=-1,0,1$ keep degrees through $2+2r$. Taylor remainders cost $C'_j(1+b_{s+1})^{C'_j} y^r t_s^{3+2r}\le p_s\varepsilon^3$. At $r=-1$ the constant uses the flat rows and unscaled covariance. There are no $S_y$ losses except on positive path derivatives, each with an accompanying $x_s^{-1/2}$. For the other terms use the Gaussian stationary identity in Integrated terms section 1. Its contracted derivative of the cubic at zero is a color-invariant **one**-form on each slice link, hence zero. The disconnected degree-four term cancels at fixed instructions. The surviving quadratic mean and cubic contraction are the second stationary jet for this $G$. This uses the actual $G$-dependent Taylor coefficients of Theorem 9.1, including higher invariant tensors where present. The ideal sum at the first occupied root is independent of its tree tags by gauge equivariance of the graph in a root-fixing frame. Subtract it before summing the covariance over the second root. Only intersecting inspection neighborhoods remain. Their number is at most $C'_j(1+b_{s+1})^4$. The omitted lengths, winding and profile errors in Integrated terms now have the same smaller rates as in section 3 or the Gaussian tail. This gives the required bound
$$
                    C'_j(1+b_{s+1})^{C'_j}\varepsilon^2
                                +p_s\varepsilon^3 .                 \tag{7}
$$
The first term has no free power of $S_y$.

All finite constants just described, reciprocals of the rates, the frequency denominators and ratios themselves can be made smaller than $(1+\log\log x_s)^{1/10}$ on the applicable finite lists by delaying entry to each index. Here and in (5) imposing a smaller power on finitely many products is permitted. This is possible since $B_g>0$, $x_{s+1}-x_s=B_g\log R$ and plateaus can be extended below a fixed new index before its first use. Make the same choices at the coarser end of a transition, including the finite segment for raising the slot weight by factors at most two. This gives $p_s y^{-c}\to0$ for each requested fixed $c>0$ and $C'_j(1+b_{s+1})^{C'_j}\le S_{x_s}^{1/10}$ as in Step (3)–(4). The actual top has regular size bounded by
$$
        C'_j(1+b_N)^{C'_j}
                 \{x_N t_N^5+x_N t_N^3 e^{-c'_j b_N}+t_N^4\},
$$
by Start (4) and Startup. This is $o(w_N)$, including at a transition. The flag factor $\exp(-3S_{x_N}^2/64+96\kappa_w)$ per flag absorbs the increased costs. Thus there is no extra top-order assumption.


## 5. Consecutive reentry and the fit

With the wave off, sections 2–4 give regular output at most $C_j w_s/R$ after delay, since $\varepsilon^2/w_s=\sqrt{x_s/y}/S_{x_s}$. Write $F(z)$ for this regular correction with the wave $z$ on, removing the constant of the flat comparison determinant. The derivative stencil $\mathcal D$ has symbol $-(1-P)P_+P$ on the output band. Its derivative at zero momentum is $-T_\mu\otimes1_d$. Thus
$$
     \|\mathcal D\|\le C_j h^2,\quad |W^\chi_{q_f}(\mathcal D)+1|\le C_j q_f,\quad
     |W^\chi_{q_f}(F)|\le C_j h^{-2}\|F\|,\quad
     \|F(z)-F(0)-z\mathcal D\|\le p_s\varepsilon|z|
                 \quad(|z|\le\varepsilon).                         \tag{8}
$$
For the last inequality apply Integrated terms (5) after removing the flat linear row on the same paths. Every remaining short linear difference has a weak factor, since the zeroth graph is zero by Bands, and the long and forced terms have already been paid. The quadratic remainder uses $|z|^2\le\varepsilon |z|$. With the disk of radius $C'_j w_s/(Rh^2)$ chosen by the pre-ratio bounds in (8), $z\mapsto z+W^\chi_{q_f}(F(z))$ sends that disk inside a quarter of itself and is a contraction on the half disk, by Cauchy after delay. This fixes a real wave on real inputs and a holomorphic wave on trial disks.

Use the two canceling copies of the signed wave stencil of Step section 3 to make the **next** short derivative zero. The second copy goes at the next short cutoff $m'=\lceil L(J_s)^{1/3}\rceil$. The finite frequency error and the long tail together cost at most $C_j e^{A m'}(q_f+e^{-A m'})\|F\|_A$ for a prescribed reserve $A$. This is bounded by $2 C_j\|F\|_A$ on requiring $A m'\le L(J_s)$. For the gauge shift take out the affine clover response in the metric (1) of Start, with its original indicator, and match the prescribed action. The mismatch of indicators stays on the exceptional list. The one scalar coefficient $d_{\rm loc}$ costs at most $C_j w_s/(R t_s^2)$. For the remaining wave test on gauge links the sine response of the classical germ has a fixed positive lower bound since $2\sin^2(q_g/2)/q_g^2\ge2/\pi^2$. The finite gauge adjustment $d_q$ can be placed at $m'$ with cost bounded as for the spin copies by the two position moments. This is Step (8) with the new unit color and full-group clover. Constants and differences on a flag are retained in the packing. Their logarithmic costs are absorbed by the same seed estimate. Take the leading ratio requirements large enough for all these finite operations before fixing $h$ and the delays. With $E_s,K_s$ the regular and exceptional outputs and $u_s$ the scalar in Readings, the result is precisely
$$
 \begin{split}
  \beta_s&=\beta_{s+1}+u_{g,s}+u_{f,s}-\Delta_s,\qquad
       |\Delta_s|=|d_{\rm loc}-d_q|\le C_j\frac{w_s}{R t_s^2}\le d_s,\\
  \|E_s\|+\|K_s\|&\le w_s/1000,\qquad h^2|z_s|\le C_j w_s/R,\qquad
                   |u_s-u_{s+1}|\le C'_j(1+\log y)n_s^4 .
 \end{split}                                                       \tag{9}
$$
The last inequality uses $4n_s^4$ coarse links, $(3R^4+1)n_s^4$ free fine links, $d$ color components and $4d$ slots per site. The Haar charts and the flat determinant carry a fixed cost per free mode at this ratio, including the appropriate log of the inverse coupling in the Gaussian normalization. The two full and two short zeros are as in sections 1–2. The output belongs to the next input ball since $w_s$ decreases with $s$. Before fitting, the right side of the first equality computes a proposal while the remaining trial couplings are still independent. Every subtraction uses its actual signs at fixed tests. None of the profile radii vary with the trial values.

For completeness put $r_s=x_s/Z(x_s)^{30}$. On trial disks $|\beta_s-c_s|<3r_s$, (9) is available with $\Delta_s$ holomorphic in $\beta_{s+1},\ldots,\beta_N$. This uses the same held arguments and complex Gaussian estimate as section 4. The shifted Wilson coefficient enters linearly at start. The complex bands include the disks by section 3. Apply
$$
      \Phi_\delta(\beta)_t=c_t+\delta+\sum_{s<t}\Delta_s(\beta).
$$
One may impose $400d_s Z(x_{s+1})^{32}\le x_{s+1}-x_s$ at every step since the increments have a positive lower bound and $Z(v)^{32}d(v)\to0$. Differentiating $v/Z(v)^{30}$ and integrating $1/(v Z(v)^2)$ give
$$
        4d_s\le r_{s+1}-r_s,\qquad
        400d_s/r_{s+1}\le Z(x_s)^{-1}-Z(x_{s+1})^{-1}.
$$
Consequently $\Phi_\delta$ maps the closed disks of radii $r_s$ into themselves. On the segment between two inputs use a complex line in the unit maximum-norm direction, with radius $r_{s+1}$ for the variables of $\Delta_s$. The total Cauchy bound is at most $1/(400Z(x))$. The fixed point is unique in these disks and holomorphic in the terminal change. Subtract the equations at two terminal values, first bounding the response by $400/399$ and then substituting back to bound its difference from one by $1/399$. This proves the derivative bounds. Consecutive subtraction yields (9) as an equality, and (2) follows from the centers. The sum of the $d_s$ divided by $\log M_{0,N}$ tends to zero by Cesàro and $M_{0,N}\ge3^N$, proving (3).

Finally, on a held history with composite comparison column $B_*$ the projected characteristic polynomial is the physical one evaluated at $B_*^T\eta$ multiplied by $\exp(-\eta^T B_* C^{-1}B_*^T\eta/2)$. This follows from Start (2), including its unit term. Integrating all finer data in this expression and pairing with the normalized reference line and two excitations gives exactly Readings. Near trivial terminal links the packed terms are absent, and removing the two stationary scalar rows and taking the gauge response gives $\beta_0$. The wave coefficient is (4). This checks the normalization on the integral that was actually used. The localized test of [the mass calculation](simple_ward.md#3-generic-nondegeneracy) now excludes at most countably many terminal changes by the response bound. Choose a fixed physical bump and $n_0$ large enough for the free-kernel thresholds at every period. This proves all three conditions without adjusting a bare parameter after the fit.
