# Complete Majorana source transport integrated over the original regular reference

## Domain and immutable suppliers

Wilson–Majorana, Issues #149/#151, continuing PR #290. Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, /root/rg_supplier. The deterministic source packet is frozen at f58bb8492022d9c07403c394197209f084f2117a. Its actual forward-noise extension is frozen at c66d4af9e075bc516e8b88b4318e7d1a9bca5c34. Neither is changed here.

This result integrates the original fine Majorana Gaussian completely, with any finite ordered family of original gluino rows and their bounded gauge marks. It then integrates every fine gauge field against the actual regular-reference probability and every intermediate gauge field/tag against the actual forward kernels. The comparison retains the complete twelve-variable terminal generating polynomial. The original signed denominator appears explicitly in the last conversion.

Use the curvature-only, translation-covariant mask of [regular_reference_ward_moments.md][reference], with its adjoint curvature argument and its fixed threshold. Its supplier domain is

\[
 V=N^4,\qquad \beta=4\log N,\qquad L=3^b\mid N,\qquad N\ge36,
 \qquad m=-d,\qquad0<d_0\le d\le1/2592 .
 \tag{1}
\]

The positive lower endpoint d_0 is fixed. Keep the original periodic spatial and antiperiodic temporal spin boundary. The [sparse elimination][sparse] gives the original skew matrix A=CD_m, the regular matrix A_*=C gamma_5(H+iP), H=gamma_5D_m, and the complete real site mask P=JJ^T, with 0<=P<=I. The source's uniform singular floor can be taken to be

\[
 g=\frac{d_0}{4(10+V_{\max})},\qquad0<g\le1.
 \tag{2}
\]

Here V_max is exactly the local Wilson-square constant in that source. Its use of d instead of d_0 gives a sharper floor at a single mass; (2) is uniform on (1). The regular weight and its normalized probability are the original ones:

\[
 p_*=\frac{\operatorname{Pf}A_*}{\operatorname{Pf}C},\qquad
 Z_*=\int e^{-\beta E(U)}|p_*(U)|\,dU,\qquad
 d\nu_*(U)=Z_*^{-1}e^{-\beta E(U)}|p_*(U)|\,dU .
 \tag{3}
\]

The energy E is the sum of the fundamental plaquette prices 1-tr(U_p)/2. The physical Pfaffian remains signed in every source integral below.

The source premises at PR #268 commit 34fc34ff52a87cc1167109fe04b976ed222040a9 are pinned unmerged suppliers. Importing their displayed lemmas does not certify their entire PR. The separate pure pressure source is pinned at e06f7e5fc21501a25af30fe8ba3a90ac63f25271. The exact blobs, declarations and line ranges are recorded in reference_integrated_sources.json.

## 1. A finite-patch curvature complement under the actual regular law

### 1.1 The eventual pure-pressure input

For the periodic probability-Haar pure SU(2) partition, [pure_su2_pressure_ratio.md][pure], equation (1), proves the two-stiffness limit at fixed lambda, uniformly when lambda stays in a compact subinterval of (0,infinity), with beta tending to infinity and

\[
 N\ge2\left\lceil(\log\beta)^2\right\rceil .
 \tag{4}
\]

Set lambda=1/2 and choose its error budget to be one. Thus there exists a source threshold beta_0, independent of N and of the fermion mass, such that for beta>=beta_0 and (4),

\[
 \frac1V\log\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}
 \le\frac92\log2+1 .
 \tag{5}
\]

The source supplies no numerical value for beta_0. Every estimate below using (5) retains this eventual threshold. In particular (5) is not asserted for every N>=36. The source explicitly includes beta=4 log N/K with fixed K>0, and compares both stiffnesses at the same period.

### 1.2 Half-stiffness comparison with the same physical mask

At a fixed N,d,d_0, the curvature-only mask, A_* and p_* are independent of the variable gauge stiffness. In the auxiliary partition Z_*(beta/2) keep precisely those same matrices. There is no mass or mask change.

In the original Wilson convention the diagonal is (4-d)I. The [pinned stencil][stencil] and [matched adjoint source audit][compatibility] fix its coefficients. Each of its eight hopping terms has norm at most one: the covariant shift, including its original seam sign, is unitary and the full spin factor (I+gamma_mu)/2 or (I-gamma_mu)/2 has norm one. Consequently

\[
 \|D_m\|\le12-d,\qquad
 \|A_*\|=\|H+iP\|\le13-d<14 .
\]

There are 12V singular values, and C is unitary. The lower floor (2) therefore gives on every field

\[
 g^{6V}\le |p_*|\le14^{6V}.
 \tag{6}
\]

Jensen's inequality for the positive probability (3), followed by (6) and (5), gives the exact chain

\[
 \begin{aligned}
 \frac\beta2\,\mathbb E_{\nu_*}E
 &\le \log\mathbb E_{\nu_*}e^{\beta E/2}
   =\log\frac{Z_*(\beta/2)}{Z_*(\beta)}\\
 &\le6V\log(14/g)
       +\log\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}\\
 &\le V\left[6\log(14/g)+\frac92\log2+1\right].
 \end{aligned}
 \tag{7}
\]

Thus

\[
 \boxed{\quad
 \frac{\mathbb E_{\nu_*}E}{V}
 \le\frac{12\log(14/g)+9\log2+2}{\beta}.
 \quad}
 \tag{8}
\]

This uses only the all-field regular floor, the bounded original stencil and the pinned pure pressure. It requires neither an independence assumption nor a local conditional-density theorem. The local logarithm comparison in the reference note is compatible with (8), but is unnecessary for this explicit constant.

### 1.3 Translation and the whole required fine footprint

The mask and gauge action are translation covariant. Translating the physical time seam is a unitary change of fermion variables, so |p_*| and the positive law (3) are translation invariant. For each fixed plaquette orientation all V translates have the same expected price. Since E sums all six orientations and all prices are nonnegative, every individual plaquette satisfies

\[
 \mathbb E_{\nu_*}\left[1-\operatorname{tr}U_p/2\right]
 \le\frac{\mathbb E_{\nu_*}E}{V}.
 \tag{9}
\]

No equality between different orientations is assumed, and no division by six is used.

Use the actual patch radius R, history constant F, depth b and footprint H_0=(R+4)(L-1) of the frozen [forward theorem][forward], equations (4), (10), (15). For 0<epsilon<=1 its fundamental-chord threshold is

\[
 r=
 \frac{\varepsilon}
 {2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j}.
 \tag{10}
\]

The initial event requires every fundamental plaquette whose vertices lie in the cover box of radius H_0+2 to have chord at most r. That box contains at most 6(2H_0+5)^4 such oriented plaquettes. Repeated periodic images only decrease the number of distinct plaquettes.

The exact squared fundamental SU(2) chord is twice its price. Markov's inequality, (8), (9) and a union bound therefore give

\[
 \boxed{
 \nu_*(\text{initial fine cap fails})
 \le\min\left\{1,
 \frac{12(2H_0+5)^4}{\beta r^2}
       [12\log(14/g)+9\log2+2]\right\}.}
 \tag{11}
\]

This controls all fine fields, including center defects invisible in the adjoint curvature. It is a local fundamental-curvature statement in the positive regular law. The extensive factor exp(constant times V) from a crude event comparison is absent because the pressure is used to estimate a mean before applying translation.

## 2. The physical Majorana integral at every source degree

### 2.1 A source-count bound through all physical zero modes

Let p_R be the original undivided, charge-normalized Pfaffian coefficient with 2k ordered physical rows. The outer-circle argument in [saturated_odd_source_locality.md][outer] gives, for arbitrary rows,

\[
 |p_R|
 \le |p_*|
 \exp\left[-\frac7{64}\operatorname{Tr}(D^\dagger D)\right]
 \left(\frac{4e^{5/4}}g\right)^k
 \sqrt{\det(RR^\dagger)}.
 \tag{12}
\]

The D in this source formula is the source's reduced active contraction iJ^dagger G^-1J, with G=H+iJJ^dagger; it is distinct from the Wilson matrix D_m. No odd-region separation condition is needed for the outer-circle argument used in (12). Such a condition enters only the later inner-circle locality estimate, which is not used here.

For completeness, the complete ordered reduced border has active block -(I-zD)B^-1, active source columns J^TA_*^-1R^T and full regular source block RA_*^-1R^T. Multiply its Pfaffian by exp((z-1)TrD/2) and divide by the unit-modulus Pfaffian of the active block at z=0. At z=1 it is exactly p_R/p_*. The source proves D normal and Re D=D^dagger D. On |z|<=5/4, a term attaching 2h sources to active columns costs

\[
 g^{-h}\,g^{-(k-h)}
 \exp\left[\frac54h-\frac7{64}\operatorname{Tr}(D^\dagger D)\right].
\]

The remaining sources keep their regular contractions. At most 2^(2k)=4^k even subsets are summed. Orthonormalize the whole row family in this estimate and restore its exterior volume; dependent rows give zero. This proves (12), including empty active spaces and saturated physical zeros. No inverse of the physical Wilson matrix or its singular active block is used.

Set the row factor by

\[
 \gamma^2=\frac{4e^{5/4}}g .
 \tag{13}
\]

Hadamard's exterior-volume bound and the fact that the damping in (12) is at most one give

\[
 \frac{|p_R|}{|p_*|}
 \le\gamma^{2k}\prod_{i=1}^{2k}\|R_i\|.
 \tag{14}
\]

All original regular contacts remain in (12) and (14). Dropping a nonnegative damping factor from an upper bound does not change the physical density.

### 2.2 The complete terminal polynomial and its norm

Fix one final macrocell and keep all twelve terminal Majorana sources xi, corresponding to the original four spinor and three adjoint-color dimensions. Retain any ordered word of ell original fine gluino rows R_1(U),...,R_ell(U), with their original gauge-dependent coefficients. Write its actual history generating polynomial as

\[
 {\cal F}_H(\xi)=
 \frac1{\operatorname{Pf}C}
 \int_{\text{original orientation}}d\lambda\,
 e^{-\frac12\lambda^T A\lambda}
 \left[\prod_{i=1}^{\ell}(R_i\lambda)\right]
 \exp\left[
       \xi^TA_H\lambda-\frac12\xi^Tc_HC^{-1}\xi
     \right].
 \tag{15}
\]

Here the Berezin functional extracts the top coefficient in the original packet order. The negative Gaussian exponent and the factor 1/Pf(C) are exactly equation (1) of the pinned [native saturation identity][native]. Its vacuum is Pf(A)/Pf(C), because there are 12V fine coordinates and 6V is even. For an ordered terminal blade of degree k, moving its sources to the left contributes the exact sign (-1)^(k ell+k(k-1)/2); the remaining ordered fine-row integral is the native undivided coefficient. These signs remain in (15). The polynomial F_D is exactly (15) with A_H replaced by A_D and c_H by c_*I, with c_*=(1-L^-1)/2. The fine Gaussian, every original fine row, every gauge mark and all gauge kernels are identical in the two readings.

The comparison uses precisely the frozen packet's c_*, including its normalized added contact (L-3)/(2L) relative to the original direct block contact 1/L.

Use precisely the exterior decomposition norm of the frozen deterministic packet, now only on the terminal source space: a decomposable k-form with row vectors v_1,...,v_k has cost at most r_xi^k product ||v_i||; take the infimum over decompositions and sum the homogeneous degrees. This is submultiplicative. It does not assign a radius to every fine variable before integrating the Gaussian.

Before multiplication by the terminal contact, the coefficient of any ordered terminal blade is, up to its fixed inherited orientation sign, the native cofactor for the ell original rows and the corresponding rows of A_H or A_D. Odd total row counts vanish. Thus (14) applies to every coefficient. The algebraic blade expansion is used to obtain an upper bound in the exterior norm; that norm is not identified with a coordinate coefficient norm.

On every real history the means satisfy ||A_H||,||A_D||<=L^-1/2. Multilinearity in each selected terminal row, followed by the exact binomial sum over all terminal blades, gives

\[
 \begin{aligned}
 \frac{\|\text{mean polynomial at }A_D\|_{r_\xi}}{|p_*|}
 &\le
 \gamma^\ell\prod_{i=1}^{\ell}\|R_i\|
 \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{12},\\
 \frac{\|\text{mean polynomial at }A_H
       -\text{mean polynomial at }A_D\|_{r_\xi}}{|p_*|}
 &\le
 \gamma^\ell\prod_{i=1}^{\ell}\|R_i\|\,
 12\gamma r_\xi\|A_H-A_D\|
 \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{11}.
 \end{aligned}
 \tag{16}
\]

Indeed a blade of degree k has k telescope terms, each containing one difference row. Summing binomial(12,k) k x^(k-1) equals 12(1+x)^11. No terminal degree is discarded, including degree twelve.

The contact is the full skew form on the twelve-dimensional terminal space. Its exterior decomposition norm is at most half its nuclear norm times r_xi^2. There are six skew singular pairs, each no greater than the operator norm of the color contact, because the original spin charge matrix is unitary. Hence, without a coordinate norm assumption,

\[
 \left\|-\frac12\xi^TcC^{-1}\xi\right\|_{r_\xi}
 \le6r_\xi^2\|c\| .
 \tag{17}
\]

Throughout the straight contact interpolation, 0<=c<=c_*I. The derivative formula for the exponential of this even Grassmann form therefore gives

\[
 \|e^{-\xi^Tc_HC^{-1}\xi/2}
      -e^{-\xi^Tc_*C^{-1}\xi/2}\|_{r_\xi}
 \le6r_\xi^2\|c_H-c_*I\|e^{6c_*r_\xi^2}.
 \tag{18}
\]

Combining (16)–(18) proves the all-field, fully Majorana-integrated estimate

\[
 \boxed{
 \begin{aligned}
 \frac{\|{\cal F}_H-{\cal F}_D\|_{r_\xi}}{|p_*|}
 \le{}&
 \gamma^\ell\prod_i\|R_i\|\,e^{6c_*r_\xi^2}
 \left[
 12\gamma r_\xi\|A_H-A_D\|
       \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{11}
 \right.\\[-2pt]&\left.\hspace{32mm}
 +6r_\xi^2\|c_H-c_*I\|
       \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{12}
 \right].
 \end{aligned}}
 \tag{19}
\]

This estimate has no factor r_lambda^(-12V). The original Gaussian was integrated using its complete undivided coefficients, rather than estimated by an extensive coefficient-extraction operator norm.

## 3. The actual fine and forward integration

Keep the exact normalized tagged October kernels and their supplied Branches hypotheses from the frozen [forward theorem][forward]. Their current-step noise stiffnesses are the literal a_j=beta_j kernel_j.penalty. The event that the initial cap holds and every required intermediate noise link has chord at most r gives

\[
 \|A_H-A_D\|\le\frac{3\varepsilon}{5\sqrt L},
 \qquad
 \|c_H-c_*I\|\le\frac{\varepsilon^2}{256}.
 \tag{20}
\]

On every history, including the complementary event,

\[
 \|A_H-A_D\|\le\frac2{\sqrt L},
 \qquad
 0\le c_*I-c_H\le\frac{L-3}{6L}I .
 \tag{21}
\]

For H_j=(R+4)(3^(b-j)-1), the actual level-j noise footprint has at most N_j=4(2H_j+3)^4 positive edges. Its conditional failure probability, uniformly in every incoming field and current physical tag, is bounded by

\[
 \min\left\{1,
 \sum_{j=1}^{b-1}N_j\,6\pi\sqrt e\,
              (1+a_j)^{3/2}e^{-a_jr^2/2}\right\}.
 \tag{22}
\]

Integrating (22) over nu_* needs no independence from the fine cap. Combining (11) and (22) gives the joint fine-and-forward failure price

\[
 \min\left\{1,
 \frac{12(2H_0+5)^4}{\beta r^2}
       [12\log(14/g)+9\log2+2]
 +\sum_{j=1}^{b-1}N_j\,6\pi\sqrt e\,
              (1+a_j)^{3/2}e^{-a_jr^2/2}\right\}.
 \tag{23}
\]

Assume the original row norms have the displayed uniform bounds sup_U ||R_i(U)||. In the next display density_j(U_(j-1),t_j,U_j) is the actual joint tag likelihood and gauge-noise density at step j from the forward theorem. Integrate the actual signed difference F_H-F_D, including all fine fields and all actual tags/intermediate fields, with incoming weight e^(-beta E), and divide by Z_*. Integrate the norm of its terminal-gauge density over terminal probability Haar. The resulting bound is

\[
 \boxed{
 \begin{aligned}
 &\int dU_b\left\|
 \frac1{Z_*}\int dU_0\cdots dU_{b-1}\,
 e^{-\beta E(U_0)}
 \sum_{t_1,\ldots,t_b}
 \left[\prod_{j=1}^b
       \mathrm{density}_j(U_{j-1},t_j,U_j)\right]
 ({\cal F}_H-{\cal F}_D)
 \right\|_{r_\xi}
 \\[2pt]
 &\quad\le\gamma^\ell\left(\prod_i\sup_U\|R_i(U)\|\right)e^{6c_*r_\xi^2}
 \Bigg\{
 \frac{36\gamma r_\xi\varepsilon}{5\sqrt L}
       \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{11}
 +\frac{3r_\xi^2\varepsilon^2}{128}
       \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{12}\\
 &\quad+
 \left[
 \frac{24\gamma r_\xi}{\sqrt L}
       \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{11}
 +\frac{L-3}{L}r_\xi^2
       \left(1+\frac{\gamma r_\xi}{\sqrt L}\right)^{12}
 \right]\\
 &\qquad\quad{}\times
 \min\left\{1,
 \frac{12(2H_0+5)^4[12\log(14/g)+9\log2+2]}{\beta r^2}
 +\sum_{j=1}^{b-1}N_j\,6\pi\sqrt e\,
                   (1+a_j)^{3/2}e^{-a_jr^2/2}
 \right\}
 \Bigg\}.
 \end{aligned}}
 \tag{24}
\]

This is an absolute bound for the original signed source integral in regular-reference units. The fine Pfaffian or cofactor phase stays in that original integral. Only the triangle inequality introduces its regular positive comparison. The comparison source polynomial uses the same actual gauge density, so it does not change the gauge transition law.

For a precise interpretation of the terminal norm, let the conditional tagged product density, including the last step, multiply F_H-F_D. First sum all tags and integrate U_0,...,U_(b-1) with that density and the incoming factor e^(-beta E(U_0))/Z_*. Take the terminal exterior norm at each U_b, then integrate dU_b in probability Haar. Applying the triangle inequality before those integrations, the last kernel's mass one, and (19)–(23) yields (24). A specified-terminal posterior would introduce its own density denominator and is not this norm.

A bounded gauge coefficient multiplying an original word costs its supremum. A finite original polynomial is handled by summing (24) over every one of its original words with those absolute coefficient costs. The polynomial and all its words remain intact; this statement specifies the price of their norm. Source counts or row norms that grow with the cutoff must keep that dependence. Products defining independent Ward histories still use their own separate fine and forward integrations.

## 4. A convergent reference-normalized regime with explicit prices

Fix b>=2, R, d_0, r_xi and a finite word with uniformly bounded original rows. Put

\[
 B=\min(\beta,a_1,\ldots,a_{b-1}),\qquad
 \varepsilon=B^{-1/3},\qquad B\ge1.
 \tag{25}
\]

These are actual stiffnesses. No relation between later tags and earlier noise is assumed. The radius r is still the exact (10), now with (25). The fine part of (23) is bounded by

\[
 12(2H_0+5)^4[12\log(14/g)+9\log2+2]\,
 \left[2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j\right]^2
 B^{-1/3}.
 \tag{26}
\]

For fixed r, the derivative of log[(1+a)^(3/2)exp(-ar^2/2)] is 3/[2(1+a)]-r^2/2. Thus the tail is decreasing for a>=3/r^2-1. In particular, if

\[
 B^{1/3}\ge
 3\left[2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j\right]^2 ,
 \tag{27}
\]

each a_j>=B satisfies that condition. The noise part of (23) is then bounded by

\[
 6\pi\sqrt e\left(\sum_{j=1}^{b-1}N_j\right)
 (1+B)^{3/2}
 \exp\left[
 -\frac{B^{1/3}}
 {2[2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j]^2}
 \right].
 \tag{28}
\]

Equation (28) tends to zero. An entirely explicit algebraic bound follows from 1+B<=2B and e^x>=x^6/6!: replace its final product by

\[
 2^{3/2}\,6!\,
 \left(2[2L^2+4\sum_{j=1}^{b-1}9^{b-j}F^j]^2\right)^6 B^{-1/2}.
\]

The two good-event terms in (24) have respectively the exact factors B^(-1/3) and B^(-2/3). Equations (26)–(28) therefore make the complete bound (24) tend to zero as the minimum actual stiffness tends to infinity, with all fixed dependencies retained. This is a fixed-depth statement. It supplies neither an all-depth constant nor a physical tuned trajectory. At b=1 the two original means and contacts agree identically, and their source difference is zero without any of these probability estimates.

## 5. Original normalization and the remaining supplier

To express exactly the same source difference in the original signed partition units, multiply (24) by

\[
 \frac{Z_*}{|Z_N|}.
 \tag{29}
\]

No cancellation or suppression of (29) has been assumed. The pinned [endpoint pressure note][endpoint] quantifies related intensive pressure costs, but does not make (29) a bounded factor on the intended common trajectory. The reference-normalized convergence of (24) consequently does not imply convergence in physical signed units.

This extends the previous forward theorem in two concrete ways. The fine curvature cap is now paid on the actual positive regular law by (11), and the full physical Majorana Gaussian is integrated in (19), avoiding an extensive generic Berezin norm. The original fine fields, signed coefficients, complete terminal source polynomial, scalar normalizations and all generated contact terms remain present. The regulator is still the fixed-negative-mass Wilson–Majorana route. A common Ward-tuned trajectory, fixed-terminal posterior bounds, current-volume pressure and connected density control remain separate requirements. No milestone or score change is claimed.

The exact replay verifies finite source identities, complete terminal degrees, native Berezin orientation, singular source saturation, row telescoping, full contact restoration, footprint counting and the algebra of the probability prices. It does not evaluate a physical multi-link Haar integral, assign a numerical value to beta_0, or run a Lean proof.

[reference]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/regular_reference_ward_moments.md
[sparse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/sparse_wilson_majorana_endpoint.md
[outer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/saturated_odd_source_locality.md
[native]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/november_qcd_spectator_saturation.md
[stencil]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Lattice/Stencil.lean
[compatibility]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/november_qcd_source_review.md
[endpoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pfaffian_pressure.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[forward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c66d4af9e075bc516e8b88b4318e7d1a9bca5c34/n1/research/november_c17_fixed_radius_20261202/macroblock_transport/forward_noise_source_transport.md

