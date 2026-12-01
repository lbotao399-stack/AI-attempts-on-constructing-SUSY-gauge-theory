# The complete stationary original-current insertion through the fixed-radius Gaussian

**25 November 2026 UTC. Human operator: Li Botao. Proposal: GPT-6 Astra Pro,
coordinating agent. Derivation: GPT-6 Astra Pro, scalar-energy agent.
Parent Issue 72; Wilson–Majorana. Canonical input:
8316bf4e302d1e3c734f433907e174c983628666.
Separate AI review is required.**

## 1. Actual scalar energy and exact scope

Use the same canonical incoming \(S_j^+\), full normalized gauge kernel,
and stationary field as in
[global_stationary_minimum_small_curvature.md](global_stationary_minimum_small_curvature.md).
On its entire admitted real small-curvature domain,
\[
\begin{split}
 \mathcal S_j(U_{*,j};\bar U)
    &=\min_U\left\{S_j^+(U)+\sum_aV_{g,a}(U,\bar U)\right\},\\
 cS_W(U_{*,j})
    &\le S_j^+(U_{*,j})
     \le\mathcal S_j(U_{*,j};\bar U),\qquad 0<g\le1/4 .
                                                               \tag{1}
\end{split}
\]
The second inequality uses the complete finite-width positivity
\(V_g\ge4(a-q)\ge0\), not a change of kernel normalization.

The conclusion below is a complete bound in the original Grassmann
and source coefficients at a fixed real coarse field. It controls
the original fine current evaluated at the actual stationary field,
followed by the actual full stationary Majorana Gaussian. It does
not replace that current by a terminal current.

At \(j=0\) this is the original microscopic Wilson current. At later
canonical depths it is the clover current of that step's actual fine
input; identifying it with the fully transported microscopic current
requires the complete inherited source dictionary.

The fine fermion radius is the existing canonical coefficient radius.
We make the finite conversion from the current's full row norm
explicit. This gives constants \(144\) and \(288\), rather than
silently identifying the exterior decomposition norm with the
canonical coefficient norm.

## 2. Every original current and curvature-pair coefficient

Keep the original clover and all output spinor indices:
\[
\begin{split}
 F_{\mu\nu}(x;U_{*,j})
  &=\frac18\sum_{p\in{\rm clover}_{\mu\nu}(x)}
                              (U_{*,j,p}-U_{*,j,p}^{-1}),\\
 (S_\mu(x;U_{*,j},\lambda))_a
  &=-\left(\gamma^{\rho\sigma}\gamma_\mu\right)_{ab}
           \operatorname{tr}
                 \left[F_{\rho\sigma}(x;U_{*,j})\lambda_b(x)\right].
                                                               \tag{2}
\end{split}
\]
The repeated \(\rho,\sigma\) run over the original ordered
orientations. Both directions of every plane remain.
The four clover leaves and their periodic multiplicities give,
by equations (8)–(10) of
[terminal_curvature_energy.md](../terminal_curvature_energy.md),
\[
 \sum_x\sum_{\mu<\nu}
           \|F_{\mu\nu}(x;U_{*,j})\|_{\rm op}^2
 \le\frac12 S_W(U_{*,j})
 \le\frac{\mathcal S_j(U_{*,j};\bar U)}{2c}.                \tag{3}
\]
The color dual norm is exactly
\(\sqrt{-\operatorname{tr}(F^2)/2}=\|F\|_{\rm op}\)
with the original normalization
\(\operatorname{tr}(T_bT_c)=-\delta_{bc}/2\).

For each fixed \(x,\mu,a\), the Euclidean row norm of the linear
functional in (2) is at most
\[
               2\sum_{\alpha}\|F_\alpha(x;U_{*,j})\|_{\rm op},
                                                               \tag{4}
\]
where \(\alpha\) runs over the six original planes.
There are twelve fine Majorana coordinates at the site \(x\).
The canonical absolute row sum is at most \(\sqrt{12}\) times
its Euclidean norm. Therefore the complete canonical row sum
in (4) is bounded by
\[
           4\sqrt3\sum_\alpha\|F_\alpha(x;U_{*,j})\|_{\rm op}.
                                                               \tag{5}
\]
Original forest rotations are orthogonal on that whole site
fiber and preserve the Euclidean bound before this conversion.
No physical color or spinor coordinate is removed.

Assign the original odd current source
\(\zeta_{x,\mu,a}\) its fixed positive radius
\(\rho_{x,\mu,a}\). At the actual canonical fine radius
\(h_{\rm fine}\), (3)–(5) and Cauchy–Schwarz over the six
planes and sites yield
\[
\begin{split}
 &\left\|
   \sum_{x,\mu,a}\zeta_{x,\mu,a}
                 \frac{(S_\mu(x;U_{*,j},\lambda))_a}{g}
                    \right\|_{h_{\rm fine},\rho}\\
 &\quad\le
  \frac{4\sqrt3\,h_{\rm fine}}g
       \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)
                    \sum_\alpha\|F_\alpha(x;U_{*,j})\|_{\rm op}\\
 &\quad\le
  \frac{12h_{\rm fine}}{\sqrt c}
   \left[\sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right]^{1/2}
   \left(\frac{\mathcal S_j(U_{*,j};\bar U)}{g^2}\right)^{1/2}.
                                                               \tag{6}
\end{split}
\]
The factor twelve is exact in this upper bound:
\(4\sqrt3\sqrt6/\sqrt2=12\).

The canonical norm is submultiplicative and includes every fine
and external degree. Using \(uv\le u^2/4+v^2\) in (6), the
complete current exponential satisfies
\[
\begin{split}
 &e^{-\mathcal S_j(U_{*,j};\bar U)/(4g^2)}
 \left\|\exp\left[
   \sum_{x,\mu,a}\zeta_{x,\mu,a}
          \frac{(S_\mu(x;U_{*,j},\lambda))_a}{g}
                    \right]\right\|_{h_{\rm fine},\rho}\\
 &\qquad\le
 \exp\left[
   \frac{144h_{\rm fine}^2}{c}
        \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right].
                                                               \tag{7}
\end{split}
\]

For the twenty-one curvature-pair sources, use the independent
commuting marks \(\eta^{\rm curv}_{x,\alpha\beta}\),
\(\alpha\le\beta\), with radii \(\rho^{\rm curv}_{x,\alpha\beta}\).
These are distinct from the original elementary odd source column
\(\eta\) used in the Gaussian completion below. Keep all six
diagonal and fifteen off-diagonal pairs. Require
\[
 \max_{x,\alpha}
 \left(2\rho^{\rm curv}_{x,\alpha\alpha}
  +\sum_{\beta<\alpha}\rho^{\rm curv}_{x,\beta\alpha}
  +\sum_{\beta>\alpha}\rho^{\rm curv}_{x,\alpha\beta}\right)
                         \le c/4.                         \tag{8}
\]
The complete curvature source exponent is
\[
 \sum_{x,\alpha\le\beta}
    \eta^{\rm curv}_{x,\alpha\beta}\,
    \frac{\operatorname{tr}
        [F_\alpha(x;U_{*,j})F_\beta(x;U_{*,j})]}{g^2}.
                                                               \tag{9}
\]
Its absolute Taylor norm is at most
\(\mathcal S_j(U_{*,j};\bar U)/(8g^2)\), since
\[
 |\operatorname{tr}(F_\alpha F_\beta)|
 \le\|F_\alpha\|_{\rm op}^2+\|F_\beta\|_{\rm op}^2
\]
and (3) applies. Let \(P_*(\lambda;\zeta,\eta^{\rm curv})\)
be the exact exponential of (9) plus the current exponent in
(7). With \(uv\le u^2/8+2v^2\) in (6), its joint complete norm is
\[
 \boxed{\displaystyle
 e^{-\mathcal S_j(U_{*,j};\bar U)/(4g^2)}
       \|P_*\|_{h_{\rm fine},\rho}
 \le
 \exp\left[
   \frac{288h_{\rm fine}^2}{c}
        \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right].}
                                                               \tag{10}
\]
For current marks alone, \(P_*\) denotes the exponential in (7)
and the constant in (10) is \(144\).

For example, the common curvature radius
\(0<\rho^{\rm curv}\le c/28\) satisfies (8), because each
plane has one twice-counted diagonal and five off-diagonal
incidences. If all sixteen current components at each fine site
have radius \(r_\zeta\), the exponents in (7) and (10) are
respectively
\[
 \frac{36864h_{\rm fine}^2}{c}
       (\text{number of fine sites})\,r_\zeta^2,\qquad
 \frac{73728h_{\rm fine}^2}{c}
       (\text{number of fine sites})\,r_\zeta^2.            \tag{11}
\]
Their density constants are independent of \(g\) and the starting
canonical depth. Their complete finite-volume norm is extensive,
as the displayed number of sites states.

## 3. The actual Gaussian uses only the original base-source shift

Use the full lifted reference at the stationary field,
\[
 L_*=D_j^+(U_{*,j})+m+Q_0^\dagger Q_0,\qquad
 G_*=L_*^{-1},\qquad
 \mathbb E(\xi\xi^T)=G_*C^{-1}.                            \tag{12}
\]
All matrices act on the original complete fine spinor-color space.
At \(j=0\) this is the physical Wilson lifted matrix. At later
canonical depths the stabilizing curvature reference and its
exact opposite interaction are those already specified in
[global_stabilized_majorana_reference.md](../../../stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md).
Use its common signed interval \(|m|\le1/(8M_f)\),
\(M_f=4374\pi^2\). The larger first-step interval can be used
with its own first-step constants. No assertion about the location
of the interacting critical mass is made.

The complete inverse and source constants are those of
[all_depth_guarded_majorana_sources.md](../../../stage40_connected_20261124/extraction/all_depth_guarded_majorana_sources.md),
equations (9)–(12), and the actual simultaneous choice (12) of
[uniform_interacting_compact_component.md](../../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md):
\[
\begin{split}
 \Lambda&=\max\{1,C_{\rm guard}
                      (\Lambda_{\rm row}+\Lambda_{\rm root})\},\\
 h_{\rm ext}&=\Lambda(432\sqrt3+1),\\
 h_{\rm fine}&=\sqrt{2\Lambda}+h_{\rm ext}+1.
                                                               \tag{13}
\end{split}
\]
The retained fermion radius is two, and the complete original
elementary-source map has \(N_\eta\le1\). Its full row, column
and root supports are part of these actual constants.

Complete the Gaussian with the original elementary sources only:
\[
 \lambda=\xi+\sqrt3\,G_*Q_0^\dagger\chi
                         -G_*C^{-1}F_R^T\eta.              \tag{14}
\]
Its base shift has the unchanged bound \(h_{\rm ext}\).
The new current sources are retained inside \(P_*\). They are
not inserted into the radius condition (13).

For every full polynomial \(R\) in the fine fermions and external
generators, the all-degree Gaussian estimate of
[majorana_forest_before_compact_integration.md](../../../stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md),
equations (3)–(4), proves
\[
\begin{split}
 &\left\|\mathbb E_{G_*C^{-1}}\!
   \left[(P_*R)
      \left(\xi+\sqrt3G_*Q_0^\dagger\chi
                    -G_*C^{-1}F_R^T\eta\right)\right]\right\|\\
 &\hspace{30mm}\le
                  \|P_*R\|_{h_{\rm fine},\rho}
             \le\|P_*\|_{h_{\rm fine},\rho}
                           \|R\|_{h_{\rm fine},\rho}.
                                                               \tag{15}
\end{split}
\]
The output norm retains the declared radius two for \(\chi\)
and all original source radii. The expectation is the normalized
auxiliary Gaussian in (12), not a normalized interacting
expectation.

For completeness, each selected degree-\(k\) Wick coefficient is
bounded by \((2\Lambda)^{k/2}\) in the actual canonical attachment
norm. Expanding which fine fields are replaced by the base shift
gives \((\sqrt{2\Lambda}+h_{\rm ext})^k\le h_{\rm fine}^k\).
The full skew Gram bound is applied before summing pairings, so
no Wick factorial is introduced. Every odd fine degree with odd
external coefficient, scalar coefficient, coincident insertion,
and full saturation is included. The proof also applies to the
complete convergent Taylor series of the commuting marks in (9).

Combining (10) and (15) gives the claimed actual weighted-source
insertion bound:
\[
 \boxed{\begin{split}
 &e^{-\mathcal S_j(U_{*,j};\bar U)/(4g^2)}
 \left\|\mathbb E_{G_*C^{-1}}\!
   \left[(P_*R)
      \left(\xi+\sqrt3G_*Q_0^\dagger\chi
                    -G_*C^{-1}F_R^T\eta\right)\right]\right\|\\
 &\quad\le
 \exp\left[
   \frac{288h_{\rm fine}^2}{c}
      \sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right]
                          \|R\|_{h_{\rm fine},\rho}.
 \end{split}}                                                 \tag{16}
\]
Again \(288\) becomes \(144\) when the curvature-pair marks are
absent. The same previously admitted interaction radius appears
on the right; there is no current-dependent radius enlargement.

Equation (16) is valid for the actual remaining polynomial \(R\),
with its actual norm. It does not assert that an unknown later
physical \(R\) is small or uniformly bounded. If \(R\) depends on
remaining gauge fluctuations, those variables remain parameters
until their own compact or Gaussian integration is performed.

## 4. All contacts and translated interactions are still exact

Let \(S_*\lambda\) denote the full list (2). Gaussian completion
of the new current mark, performed only as an identity after (15),
gives
\[
\begin{split}
 &\mathbb E_{G_*C^{-1}}
 \left[
 e^{\zeta^TS_*
    (\xi+\sqrt3G_*Q_0^\dagger\chi-G_*C^{-1}F_R^T\eta)/g}
 R(\xi+\sqrt3G_*Q_0^\dagger\chi-G_*C^{-1}F_R^T\eta)
 \right]\\
 &=\exp\left[
  \frac{\sqrt3}{g}\zeta^TS_*G_*Q_0^\dagger\chi
  -\frac1g\eta^TF_RG_*C^{-1}S_*^T\zeta
  -\frac1{2g^2}\zeta^TS_*G_*C^{-1}S_*^T\zeta
          \right]\\
 &\qquad{}\times
 \mathbb E_{G_*C^{-1}}\!
 \left[
 R\left(\xi+\sqrt3G_*Q_0^\dagger\chi-G_*C^{-1}F_R^T\eta
                          -\frac1gG_*C^{-1}S_*^T\zeta\right)
 \right].
                                                               \tag{17}
\end{split}
\]
The curvature exponential (9), independent of fine fermions,
multiplies both sides unchanged. Equation (17) has exactly the
mixed source term, retained-field/current term and quadratic
current contact of
[curved_stationary_source_transport.md](../step/curved_stationary_source_transport.md),
equations (11)–(13). The full substitution in the last line acts
on every occurrence of \(\lambda\) in every original interaction.
The bound (16) controls the whole expression on the right through
the expression on the left; it never estimates the last line at
a growing translated radius by itself.

The complete physical current at a fluctuating field is recovered
by the exact factorization
\[
 e^{\zeta^TS(U,\lambda)/g}
   =e^{\zeta^TS(U_{*,j},\lambda)/g}
      e^{\zeta^T[S(U,\lambda)-S(U_{*,j},\lambda)]/g}.        \tag{18}
\]
The exponents are even in the combined fine and external algebra,
so this identity has no omitted ordering term. The second factor
stays in \(R\), with its complete centered-current estimate when
that estimate applies. Similarly every curvature-pair mark keeps
the difference between its value at \(U\) and at \(U_{*,j}\)
in \(R\). Its coefficient norm is a separate requirement. No
curvature mark or interacting/source term is discarded.

## 5. Physical normalization and declared supports

The exact scalar and elementary-source factor multiplying the
normalized expectation in (15) is
\[
\begin{split}
 3^{-6V_c}\frac{\operatorname{Pf}(CL_*)}{\operatorname{Pf}C}
 \exp\bigg[
 &-\frac12\chi^TC(3\mathbf1-3Q_0G_*Q_0^\dagger)\chi\\
 &+\sqrt3\,\eta^TF_RG_*Q_0^\dagger\chi
 -\frac12\eta^TF_RG_*C^{-1}F_R^T\eta\bigg].
                                                               \tag{19}
\end{split}
\]
Here \(V_c\) is the number of coarse sites. The lifted gap justifies
the normalized auxiliary Gaussian. The scalar fine Pfaffian in
(19) remains part of the actual gauge density. The physical
partition function or a retained physical Pfaffian has not been
divided out.

The original gauge-kernel baseline, stationary scalar exponential,
Gaussian Hessian determinant, Haar densities and complete guarded
Jacobian remain exactly as in Section 1 of the stationary-source
note. In particular the bound (16) spends one quarter of the
same \(\mathcal S_j(U_{*,j};\bar U)/g^2\) in the actual scalar
factor \(e^{-\mathcal S_j(U_{*,j};\bar U)/g^2}\). It leaves its
remaining three quarters. It is not a bound on a physical
source-normalized ratio, and it changes no normalizer.

Every source coefficient keeps its original fine-site label and
clover leaves. The actual stationary substitutions attach all
their coarse supports. Each Gaussian contraction attaches the
full \(G_*\) support; each base shift keeps its complete averaging,
forest and elementary-source support. In (17) the quadratic
contacts retain both current endpoints and the entire connecting
inverse coefficient. These supports are never reduced to their
endpoints or replaced by a terminal current support.

The energy inequality (3) is pointwise on real backgrounds.
It does not bound the complete absolute sum of coarse Taylor
coefficients with those supports at a fixed analytic radius.
For example, at a flat real base the scalar energy is zero, while
the stationary current can have a nonzero first coarse derivative
divided by \(g\). The exact moving-radius obstruction in
[stationary_current_radius_obstruction.md](../step/stationary_current_radius_obstruction.md)
therefore remains valid for the unchanged unweighted analytic
primitive norm. Equations (7), (10) and (16) do not contradict it.

The new result supplies a real-background energy-weighted bound
for the whole stationary original-current polynomial through one
actual fixed-radius Gaussian. It leaves the actual full rough-region
joining, curved analytic coefficient estimates, every next-input
condition and critical physical-source normalization open.
There is no change to C14, C15 or the frozen score 40.

## 6. Inputs and verification

The scalar minimum proof used here is blob
850243d8d8b7f7f679fb087e0e46ea664f279d16, with separate approved
[review](../reviews/global_stationary_minimum_small_curvature_review.md).
The current-energy input is blob
40441c85f5f054f5c73ce456cb8df16ac10ed1e9; the complete stationary
translation input is blob
21c07cb88364f14ef00262429d618aa64b5b1b51.

The canonical Majorana forest input is blob
08960e226b35d863f765518642d6941dde22fb3e, its full analytic Gram
input is blob c3164539b470265661eadf373a58d913be1f58ac, and the
all-depth guarded covariance/source input is blob
6fc4b75abe882cb535afa5c18d02b2cbfb5c740a.
The proof above retains their actual canonical radius and mass domain.
The finite row conversion and all constants in (6)–(11) were
calculated directly. No numerical test is substituted for the
complete Gaussian coefficient estimate.
