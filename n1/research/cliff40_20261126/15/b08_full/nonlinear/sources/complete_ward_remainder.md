# Complete interacting remainder of the original Wilson Ward defect

26 November 2026 UTC. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, `b08_new_scope` agent. Scientific main:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`. The published physical-source
and complete-saturation inputs are pinned to PR166
`0b83f55fcd615546352215349b2bf361a5dc6a58`.
Separate review is recorded outside this authored note.

**Result.** Under the actual first canonical law at identity coarse
center, the entire nonlinear remainder of the part of the original
mass-independent Ward defect that is linear in the gluino, paired with
the original curvature probe, has the explicit `g^3` bound (17).
The original point-split cubic has the separate `g^3` bound (21).
The complete lattice Bianchi defect has zero first derivative and the
sharper bound (18). The comparison keeps the complete first derivative
inside the same interacting expectation. All four clovers, all spinor
positions, the signed mass interval, original contacts, full fermion
saturation and the rough gauge complement remain.

This is a conditional absolute comparison. It does not supply a lower
bound for the raw Ward determinant, a relative Ward mass estimate, or
an estimate after integrating every coarse gauge background. B08 remains
open and the accepted Wilson count remains 40.

## 1. Original action, defect and conditional normalization

The original current and full odd variation are those of
[`current_and_ward.md`](sources/current_and_ward.md), Git blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
The color generators are `T_a=-i sigma_a/2`. The clover has no factor
`1/g`:

\[
 F_{\mu\nu}(x)=\frac18\sum_{p\in\operatorname{clover}_{\mu\nu}(x)}
 (U_p-U_p^{-1}),\quad
 \gamma(F^a)=\sum_{\rho<\sigma}\gamma_\rho\gamma_\sigma F_{\rho\sigma}^a,
 \quad \chi=\sum_a\gamma(F^a)\lambda^a .                 \tag{1}
\]

The four ordered paths are
`(+mu,+nu,-mu,-nu)`, `(+nu,-mu,-nu,+mu)`,
`(-mu,-nu,+mu,+nu)`, `(-nu,+mu,+nu,-mu)`.
The symbol `chi` in (1) denotes the original composite current;
the retained Majorana variable in the blocking formula is a different
object. The current dictionary is canonical and mass independent.
If a hopping variable is used, its exact conversion remains
`lambda=sqrt(2 kappa) chi_hopping`, `kappa=1/[2(m+4)]`, including
every original source multiplier.

Write `B_0=B-m chi`, using precisely the original local defect:

\[
\begin{aligned}
 B_0={}&-R_{\rm product}-R_{\rm Bianchi}-R_{\rm force}
                 +\sum_a\gamma(F^a)(W\lambda)^a+B_{\rm cubic},\\
 W={}&\sum_{\mu=0}^3\left[1-\frac12(T_\mu+T_\mu^\dagger)\right],\\
 R_{\rm product}={}&\frac12\sum_{\mu,a}\left[
 \gamma((T_\mu F)^a-F^a)\gamma_\mu((T_\mu\lambda)^a-\lambda^a)
 -\gamma((T_\mu^\dagger F)^a-F^a)\gamma_\mu
                         ((T_\mu^\dagger\lambda)^a-\lambda^a)\right],\\
 R_{\rm Bianchi}={}&\sum_{i<j<k,a}\gamma_i\gamma_j\gamma_k
 \left(\nabla_i^cF_{jk}-\nabla_j^cF_{ik}+\nabla_k^cF_{ij}\right)^a\lambda^a,\\
 R_{\rm force}={}&-\sum_{\nu,a}\gamma_\nu
           \left(\sum_\mu\nabla_\mu^cF_{\mu\nu}-E_\nu\right)^a\lambda^a,\\
 E_\nu^a(x)={}&-\frac12\left[
 X_{(x,\nu),a}S_W+
 (\operatorname{Ad}U_{x-\nu,\nu}^{-1})^{ab}X_{(x-\nu,\nu),b}S_W\right],\\
 B_{\rm cubic}(x)={}&\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
 \left[\lambda^TC\left(X_{(x,\mu),a}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
              X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
                                                               \tag{2}
\end{aligned}
\]

Every transported gluino in (2) has the original thermal seam sign;
the periodic curvature transport has none. All terms in (2) are mass
independent. The cubic term is the full two-endpoint expression.

Use the actual original forest/81-path first law, at `bar U=I`:

\[
 d\mu_{\rm av}(U\mid I,m)=H_{\rm lift}(I,m)^{-1}
 e^{-S_W(U)/g^2}\prod_{\bar e}K_g(I\mid U)
 \mathcal W_f(U,m)\,dH(U),
 \quad
 \mathcal W_f=\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}>0,
 \quad L=D_W+Q^\dagger Q .                                \tag{3}
\]

The original normalized gauge kernels, all their denominators and all
forest Haar variables are in (3). The mass interval is
`|m|<=1/2592`. The body of the blocked density is
`H_body=3^(-6 V_c) H_lift`. Fully saturated coefficients below are
normalized by `H_lift`, not by `H_body`.

A hat over an insertion denotes its raw integral against the gauge
weight in (3) and the full original Majorana integral with
`exp(-lambda^T C D_W lambda/2)`. Equivalently it is the complete
blocked coefficient after every retained Majorana generator is
integrated, with the original `3^(-6 V_c)` factor. It is not divided
by the signed conditional physical partition integral.

The actual-law input and the published physical-source proof give
the exact real forest coordinates `u_e=g z_e`, with stationary
coordinate zero, and the common constants

\[
 \mathbb E_{\rm av}e^{t_0|z_e|^2}\le B,\qquad
 t_0=\frac1{122688\pi^2},\qquad B\ge1.                    \tag{4}
\]

The original full compact domain, including its rough complement,
is included in (4). Forest links have `u_e=0`.

## 2. Exact comparison in the original forest coordinates

The original forest change is
`U_xy=Omega_x V_xy Omega_y^{-1}`, `lambda_x=Ad(Omega_x) psi_x`.
Every complete term in (2) is invariant under this change: paired
adjoint rotations cancel in the clover/current terms; the endpoint
force and the differentiated Wilson matrix transform with the same
original endpoint rotations. The full independent Haar factors stay
in the measure. Colored source factors, when present, retain their
original rotations and their unit row norms.

For the following derivative, keep every `psi` and source variable
fixed, and replace each nonforest fine link by

\[
             V_e(s)=\exp(+i s\,u_e\cdot\sigma/2),\qquad 0\le s\le1.
                                                               \tag{5}
\]

Let `B_0^(1)` denote the first derivative at `s=0` of all four terms
in the first line of (2) preceding `B_cubic`. This definition fixes
its complete row and all original shifts. Since those four terms
vanish at `s=0`, the exact identity is

\[
\begin{aligned}
 B_0(V,\psi)-B_0^{(1)}(u,\psi)
 ={}&\int_0^1(1-s)\frac{d^2}{ds^2}
 \left[-R_{\rm product}-R_{\rm Bianchi}-R_{\rm force}
                    +\gamma(F^a)(W\psi)^a\right]_{V(s)}ds\\
 &+B_{\rm cubic}(V,\psi).                                 \tag{6}
\end{aligned}
\]

The first derivative in (6) is evaluated under the same law (3) as
the original expression. Formula (6) is an identity on all original
real compact coordinates; the integral retains every higher degree.

## 3. Complete word calculation, including the actual force

Expand each clover as its eight ordered fundamental words, each
with coefficient magnitude `1/8`. Move any gluino transport onto
its paired curvature by exact orthogonality. For a transport `h`
and its periodic adjoint action, the product term becomes the four
original terms

\[
 (\operatorname{Ad}h F_y-F_x)\cdot
                    (\epsilon\operatorname{Ad}h\psi_y-\psi_x)
 =\epsilon F_y\cdot\psi_y
 -(\operatorname{Ad}hF_y)\cdot\psi_x
 -\epsilon(\operatorname{Ad}h^{-1}F_x)\cdot\psi_y
 +F_x\cdot\psi_x .                                       \tag{7}
\]

The original Clifford matrix between the factors is kept in every
term of (7); `epsilon` is the original seam sign. Every resulting
word has length at most six.

For completeness, each occurrence of a link in a plaquette force
is rooted exactly as follows. Write its ordered plaquette as
`A U_e B` for a positive occurrence and `A U_e^{-1} B` for a
negative occurrence. Cyclicity of the fundamental trace gives
the rooted words `U_e B A` and `B A U_e^{-1}`, respectively.
Since `S_W=2 sum_p(2-tr U_p)`,

\[
 X_{e,a}S_W\big|_p
 =\frac{\epsilon_{p,e}}2
       (U_{p,e}-U_{p,e}^{-1})^a .                          \tag{8}
\]

Here the superscript means the coefficient of `T_a`, and
`epsilon_(p,e)` is the occurrence sign. To check the factor,
write the actual matrix as `U=q_0 I-i q dot sigma=q_0 I+2q^a T_a`.
Then `-2 tr(T_a U)=2q^a` and `(U-U^{-1})^a=4q^a`.
The endpoint average in (2) therefore contributes coefficient
magnitude `1/4` to each of its twelve plaquette differences for
each direction. The incoming force keeps the complete conjugation
by `U_(x-nu,nu)^{-1}`.

The complete budgets are:

| Original part of the linear-in-gluino defect | Literal ordered words | Sum of coefficient magnitudes |
|---|---:|---:|
| `gamma(F) W psi` | 576 | `6*4*(1+1/2+1/2)=48` |
| `-R_product` | 1536 | `4*2*(1/2)*6*4=96` |
| `-R_Bianchi` | 192 | `4*3=12` |
| `gamma_nu sum_mu nabla_mu^c F_mu nu psi` | 192 | `4*3=12` |
| `-gamma_nu E_nu psi` | 96 | `4*12*2*(1/4)=24` |
| **Entire expression** | **2592** | **192** |

Every word has length at most six. On the integer cover the whole
support has 256 different positive-link representatives and 121
vertices, all at distance at most three from `x`. Its gluino
endpoints are `x` and its eight nearest neighbors. Periodic
identifications can only reduce these counts; all windings and all
thermal signs remain. A local support weight at exponent `a`
therefore costs at most `exp(121 a)`, and all translates through a
fixed vertex cost at most 121. These are supports of the actual
insertion, not a statement about connected decay after integration.

## 4. Exact zero of the full first Bianchi derivative

For an oriented path occurrence `(e,epsilon)`, (5) gives

\[
 \left.\frac d{ds}F_{\rho\sigma}(V(s);x)^a\right|_{s=0}
 =-\frac14\sum_{p\in\operatorname{clover}_{\rho\sigma}(x)}
                       \sum_{(e,\epsilon)\in p}\epsilon u_e^a .
                                                               \tag{9}
\]

For an explicit stencil, let `T_mu` in the next two formulas mean
the original shift with its gauge link set to identity, acting on
the periodic link-coordinate arrays. Then (9) equals

\[
 -\frac14(1+T_\rho^{-1})(1+T_\sigma^{-1})
              [(1-T_\sigma)u_\rho^a+(T_\rho-1)u_\sigma^a].
                                                               \tag{10}
\]

Apply `(T_i-T_i^{-1})/2` to the `jk` plane, subtract the corresponding
`j,ik` term and add the `k,ij` term. Every coefficient of every link
coordinate cancels. Consequently, for all four distinct triples,

\[
 \left.\frac d{ds}
 (\nabla_i^cF_{jk}-\nabla_j^cF_{ik}+\nabla_k^cF_{ij})(V(s))
                                      \right|_{s=0}=0.          \tag{11}
\]

Transport derivatives give zero here because the unvaried curvature
is zero. No momentum is selected or omitted. Each complete triple
contains 48 words, total coefficient magnitude three, and maximum
length six. The complete nonlinear triple remains in (6).

The same exact word differentiation checks the force stencil,

\[
 \left.\frac d{ds}E_\nu(V(s))^a\right|_{s=0}
 =\frac12(1+T_\nu^{-1})\sum_{\mu\ne\nu}(T_\mu^{-1}-1)
       [(T_\mu-1)u_\nu^a-(T_\nu-1)u_\mu^a].              \tag{12}
\]

Equations (7), (9), (12), and the original flat Wilson shifts give
every coefficient of `B_0^(1)`. Its force, product and Wilson pieces
are all retained. The general two-curvature lifting principle in
the earlier [curvature note](sources/prior_curvature_lifting.md)
is prior art; the actual-law estimate below uses the complete local
word counts of this original defect.

## 5. The complete nonlinear row and actual `g^3` bound

For any ordered word of length at most six, differentiating its
real unitary factors in (5) gives

\[
 \left\|\frac{d^2}{ds^2}U_{\rm word}(s)\right\|
       \le\frac14\left(\sum_{e\ {\rm in\ the\ word}}|u_e|\right)^2.
                                                               \tag{13}
\]

Repeated occurrences are counted. For a real quaternion matrix,
the Euclidean norm of its complete color vector is at most twice
its operator norm. The integral in (6) supplies another factor
`1/2`. Every original Clifford word is unitary. Thus the full row
norm of that integral is bounded by

\[
 \frac14\sum_{\rm all\ 2592\ words}|c_{\rm word}|
                      \left(\sum_{e\ {\rm in\ the\ word}}|u_e|\right)^2.
                                                               \tag{14}
\]

The row contains every fine spinor and color position. For any
unit output spinor row, its `L^p(mu_av)` norm is at most

\[
  \frac{192\cdot6^2}{4}\,g^2
           \sup_e\|\,|z_e|\,\|_{2p}^2
       =1728g^2\sup_e\|\,|z_e|\,\|_{2p}^2.                \tag{15}
\]

The original `chi` row has price `24g sup_e || |z_e| ||_p`.
The actual moments in (4) give

\[
 \mathbb E|z_e|^2\le\frac{\log B}{t_0},\quad
 \mathbb E|z_e|^4\le\frac{2B}{t_0^2},\quad
 \mathbb E|z_e|^3\le\frac{\sqrt{2B\log B}}{t_0^{3/2}} .  \tag{16}
\]

Minkowski and Holder apply also to distinct links; no independence
is required. Combining (14)--(16) with the full two-row saturation
theorem, whose existing constants are
`M=2592`, `q=544239649/544242241`, proves, for any pair of unit
output spinor rows at arbitrary `x,y`,

\[
 \boxed{\displaystyle
 \frac{\left|\widehat{
 (B_0-B_0^{(1)}-B_{\rm cubic})(x)\,\chi(y)}\right|}
                   {H_{\rm lift}(I,m)}
 \le41472\,M q^{6V_c-1}g^3
                 \frac{\sqrt{2B\log B}}{t_0^{3/2}} .}     \tag{17}
\]

The comparison is simultaneous for the entire original signed mass
interval and the common actual-law coupling domain. Keeping only
the complete Bianchi part of the word budget gives `108` in (15),
because `12*6^2/4=108`. Its first derivative is exactly zero, so

\[
 \boxed{\displaystyle
 \frac{|\widehat{R_{\rm Bianchi}(x)\chi(y)}|}{H_{\rm lift}(I,m)}
 \le2592\,M q^{6V_c-1}g^3
                       \frac{\sqrt{2B\log B}}{t_0^{3/2}} .} \tag{18}
\]

The same bounds hold for any unit output spinor row because every
Clifford word preserves its norm. Thus the original unitary `C` or
`C gamma_0` can be absorbed into that row before summing the four
diagonal terms of the spinor trace. The absolute trace costs at most
four times these bounds. All four output spinor positions remain.
An original timeslice sum costs its full
number `V_s` of spatial sites. A centered difference has sum of
absolute coefficients one, so all its original terms are included
at that price. These estimates do not assert distance decay or a
cutoff-uniform ratio to a separated Ward signal.

## 6. Complete point-split cubic price

For one original positive link `e=(x,mu)` and a real unit color
direction, write its color generator as `ad(T_n)`, and its complete
adjoint rotation as `R=Ad U_e`. The differentiated Wilson matrix
has exactly the two endpoint blocks

\[
 X_{e,n}D_W=
 \begin{pmatrix}
 0&-\epsilon\,(1-\gamma_\mu)\otimes\operatorname{ad}(T_n)R/2\\
 +\epsilon\,(1+\gamma_\mu)\otimes R^{-1}\operatorname{ad}(T_n)/2&0
 \end{pmatrix}.                                             \tag{19}
\]

Both endpoints contain all twelve spin-color positions. The full
color matrix has rank two and singular values `1,1,0`. Each of the
two spin matrices `(1+gamma_mu)/2`, `(1-gamma_mu)/2` has rank two
and norm one. The two off-diagonal blocks have disjoint input and
output endpoint spaces. Therefore the complete matrix in (19) has
rank eight and operator norm one, for every compact link and either
seam sign. Multiplication by the unitary original charge matrix
preserves both facts and makes it skew.

The unitary congruence normal form of a rank-eight skew matrix of
norm one has four two-by-two skew blocks, each coefficient of
magnitude at most one. Hence the entire polynomial
`lambda^T C (X_(e,n) D_W) lambda` is a sum of four products of two
unit rows, with coefficient magnitudes at most two. Its full
two-row decomposition price is at most eight. This is an exact
factorization of the whole polynomial on all endpoint generators.

The incoming direction in (2) is a row of `Ad U^{-1}` and has unit
length, so it has the same price. The external original row
`(gamma_mu lambda_x^a)` has norm one for any unit output spinor
row. Retaining every direction, color and both endpoints
gives the full three-row price

\[
          \frac{g^2}{4}\cdot4\cdot3\cdot(8+8)=48g^2 .     \tag{20}
\]

Pair with the original `chi` row and apply the complete four-row
saturation bound. Equations (4), (16) give

\[
 \boxed{\displaystyle
 \frac{|\widehat{B_{\rm cubic}(x)\chi(y)}|}{H_{\rm lift}(I,m)}
 \le1152\,M^2q^{6V_c-2}g^3\sqrt{\frac{\log B}{t_0}} .}    \tag{21}
\]

All coincident exterior products remain; an actual repeated row
vanishes by its ordinary Grassmann identity. No coincident Fierz
replacement of the point-split expression has been made.

Combining (17) and (21) yields the advertised complete comparison:

\[
 \boxed{\displaystyle
 \frac{|\widehat{(B_0-B_0^{(1)})(x)\chi(y)}|}{H_{\rm lift}(I,m)}
 \le g^3\left[
 41472M q^{6V_c-1}\frac{\sqrt{2B\log B}}{t_0^{3/2}}
 +1152M^2q^{6V_c-2}\sqrt{\frac{\log B}{t_0}}
                         \right].}                         \tag{22}
\]

## 7. Every source degree and original mass insertion

The complete saturation input states for any `2r` original linear
rows, including their entire original-original contact,

\[
 |\widehat{\text{ordered product of }2r\text{ rows}}|
 \le H_{\rm lift}\,M^r q^{\max(6V_c-r,0)}
                        \mathbb E_{\rm av}\prod\|\text{row}\|.
                                                               \tag{23}
\]

For `2k` additional original physical rows, let their inherited
weights be `w_j=24` for `chi,S_mu` and `w_j=12` for `T_0`,
with the full absolute coefficients of any original spatial sums
included. Holder and (4) give the following complete coefficient
bounds for the two summands of (6), each paired with `chi(y)`:

\[
\begin{aligned}
 \frac{|\widehat{(B_0-B_0^{(1)}-B_{\rm cubic})\chi
                                  \prod_{j=1}^{2k}O_j}|}{H_{\rm lift}}
 &\le41472M^{k+1}q^{\max(6V_c-k-1,0)}g^{2k+3}
 \left(\prod_jw_j\right)
          \frac{B\sqrt{(k+1)!(k+2)!}}{t_0^{k+3/2}},\\
 \frac{|\widehat{B_{\rm cubic}\chi\prod_{j=1}^{2k}O_j}|}{H_{\rm lift}}
 &\le1152M^{k+2}q^{\max(6V_c-k-2,0)}g^{2k+3}
 \left(\prod_jw_j\right)
          \frac{B\sqrt{k!(k+1)!}}{t_0^{k+1/2}} .             \tag{24}
\end{aligned}
\]

At `k=0`, the sharper bounds are (17) and (21). The order and all
signs of the source product stay unchanged before its absolute
value is taken. Odd additional total source degree has zero final
Berezin coefficient; its unsaturated coefficient and its Ward
variation are still part of the original functional.

For any positive finite original source radii, let `A_source` be the
sum of each radius times its inherited physical-row weight. The
entire finite source exponential, paired with the two respective
terms, is bounded by

\[
\begin{aligned}
 &\frac{41472M q^{6V_c-1}g^3B}{t_0^{3/2}}
 \sum_{k\ge0}\frac{\sqrt{(k+1)!(k+2)!}}{(2k)!}
               \left(\frac{Mg^2A_{\rm source}^2}{qt_0}\right)^k,\\
 &\frac{1152M^2 q^{6V_c-2}g^3B}{\sqrt{t_0}}
 \sum_{k\ge0}\frac{\sqrt{k!(k+1)!}}{(2k)!}
               \left(\frac{Mg^2A_{\rm source}^2}{qt_0}\right)^k.
                                                               \tag{25}
\end{aligned}
\]

Both numerical series converge at every finite `A_source`; they
majorize the unchanged terminating source polynomial. For mixed
colored and physical tags use (23) coefficient by coefficient.
For a coefficient with `r` additional rows, where `r` is even,
and `p` physical curvature rows among them, the first line of (24)
has `M^(r/2+1)`, `q^max(6V_c-r/2-1,0)`, `g^(p+3)`, and the
moment `sup_e E|z_e|^(p+3)`; its constant is 41472 times all
additional row weights. The second line has `M^(r/2+2)`,
`q^max(6V_c-r/2-2,0)`, `g^(p+3)`, the moment
`sup_e E|z_e|^(p+1)`, and constant 1152 times all row weights.
The precise moment bound for every positive integer `d` is

\[
 \mathbb E|z_e|^d\le
 \frac{(\lceil d/2\rceil!B)^{d/(2\lceil d/2\rceil)}}{t_0^{d/2}}.
                                                               \tag{26}
\]

This includes all mixed parities. General polynomial spectators
are bounded by their full canonical coefficient sums, uniformly
over the original compact gauge fields, or left inside the
expectation in (23).

Because the entire canonical insertion in (6) is mass independent,
the `j`th raw mass derivative inserts the original
`(-lambda^T C lambda/2)^j`. Its complete `2j`-row decomposition
cost is `j! binom(6V_0,j)`. Thus every raw coefficient bound above
extends by multiplying its numerical prefactor by

\[
                    j!\binom{6V_0}{j}M^j                 \tag{27}
\]

and replacing `q^max(6V_c-r,0)` by
`q^max(6V_c-r-j,0)`. For `j>6V_0`, the raw derivative is zero.
The denominator in this statement is the fixed `H_lift` at the
base mass; differentiating a ratio also differentiates its
normalizer. Equation (27) retains the explicit volume price and
does not claim a uniform logarithmic mass-response estimate.

The physical coupling derivative fixes the original links, not the
rescaled coordinate `z`. With `beta=4/g^2`, it includes the entire
gauge score, every normalized-kernel score and any normalizer
derivative. The original cubic also contributes its explicit
derivative

\[
             \partial_\beta(g^2/4)=-\frac1{\beta^2}.       \tag{27a}
\]

Differentiating the right side of (22) at fixed `z` does not bound
that response. No coupling-response estimate is inferred here.

## 8. Exact Ward identity, conditional kernel mark and remaining work

The original full Ward identity is

\[
 -\sum_{x,\mu}(\partial_\mu^c\xi_x)^TC
                  \langle S_\mu(x)O\rangle
 =g\langle Q_\xi O\rangle
        -\sum_x\xi_x^TC\langle[B_0(x)+m\chi(x)]O\rangle . \tag{28}
\]

Every contact, every complete `g Q_xi` source mark and the thermal
seam remains in (28). Inserting (6) is an exact replacement by
its first derivative plus both displayed remainders. Conditioning
on the coarse gauge field introduces an additional original kernel
mark: apply (28) to
`[prod K_g(bar U|U)] O`. Its varied insertion is exactly

\[
 gQ_\xi\left[\left(\prod K_g\right)O\right]
 =g\left(\prod K_g\right)Q_\xi O
          +g\left[Q_\xi\left(\prod K_g\right)\right]O .   \tag{29}
\]

The second term, including every normalized-kernel denominator,
has not been absorbed into `B_0` or bounded by (22). After actual
integration over every coarse field it vanishes by the exact kernel
normalization; the bound at the single center `I` cannot be used
in place of that full integration. This distinction is necessary
when the original Ward identity and renormalization map are studied
together.

The leading term `hat(B_0^(1) chi)` still needs a comparison with
the original current determinant under the same full law. The
common physical partition factor cancels from the original B08
mass ratio. The remaining denominator is the raw current
determinant; no separate quantitative physical partition-function
lower bound is imposed here.

The actual moments (4) do not prove the Gaussian odd-moment
cancellation needed to improve (22) to `g^4`. That improvement
would require a quantitative estimate for the odd part of the
full interacting law and the full source contraction, including
the gauge action, normalized kernels and lifted Pfaffian. The
existing local density proof controls their complete nonquadratic
remainders but does not establish the requisite odd marked
comparison. No even-law assumption is added.

The new PR75 scalar mass convexity input supplies a physical
partition-function inequality, not the signed original-current
response used here. The new PR163 finite positive-coupling anchor
and E07 contact calculations do not replace the remaining relative
current estimate. The earlier marked Ward closure theorem assumes
the marked activity budget. Equations (17), (21), (24) supply a
specific complete actual conditional defect budget, not that
unproved source-relative connected budget.

## 9. Exact verification and provenance

Run `python verify_complete_ward_remainder.py --check` in this
directory. The verifier regenerates all 2592 ordered words,
their five complete budgets, all stencil derivatives, the 256-link
and 121-vertex supports, and all four zero Bianchi derivatives.
Four nonflat rational quaternion fixtures, with independently
varied seam signs, compare the entire original definitions with
the word formulas at all 4032 spinor/color matrix entries. The
force is also checked directly by differentiating the plaquette
action at every original endpoint/color direction. Twenty-four
full two-endpoint matrices check rank eight, exact unit singular
values and the original charge-skew orientation. The quaternion
and Clifford arithmetic is exact. These checks accompany the
analytic word, moment and saturation proofs; they do not infer a
probability bound from samples.

All immutable sources and their exact Git blobs are in
`source_registry.json`. The certificate pins this proof, the full
verifier and that registry. No formal proof-assistant declaration
or B08 completion is asserted.
