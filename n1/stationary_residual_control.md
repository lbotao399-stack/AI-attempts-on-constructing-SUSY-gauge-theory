# Controlled symmetry error without an exact stationary lift

This note turns a solver residual into a **classical symmetry-error
certificate**. It uses the Gaussian blocking construction already present
in [joint_bv.md](joint_bv.md). It does not replace the compact-link action
or identify the two blocking kernels. An approximate lift is allowed to
have a nonzero residual, and that residual is retained in every identity.

The first result is an exact action-Ward formula. The second gives an
explicit rational error bound for the actual constant SU(2) sector of the
joint block. The third is its BV extension, including the terms required
when the approximate lift depends on antifields. None of these statements
turns a small classical error into a quantum Ward estimate without the
additional insertion bounds in [quantum_ward_control.md](quantum_ward_control.md).

## 1. The exact residual identity

Retain the fine fields `phi`, coarse fields `v`, fixed even block `B`, and
Gaussian `G(v-B phi)` of the existing blocking construction. Let
`tilde phi(v)` be any differentiable approximate lift and set

$$
\widetilde S(v)=S(\widetilde\phi(v))+G(v-B\widetilde\phi(v)),
\qquad
e=S'(\widetilde\phi)-B^T G'(v-B\widetilde\phi).
$$

The transpose here is the existing graded transpose. For the fermion
component use the left-variation convention
`delta S=E_A delta A+(delta psi)^T C E_psi`. In the displayed collective
pairings this ordering is understood. No absolute value is assigned to a
Grassmann generator.

Suppose the fine action has a symmetry `delta phi`, including its odd
spinor parameter, so the full variation is even. Choose the approximate
coarse transformation by evaluating the same fine transformation on the
approximate lift:

$$
\widetilde\delta v=B\,\delta\phi(\widetilde\phi).
$$

Differentiate the composed action, retaining the residual term:

$$
\begin{aligned}
\widetilde\delta\widetilde S
&=\langle G',\widetilde\delta v\rangle
 +\langle e,(\mathrm d\widetilde\phi)\widetilde\delta v\rangle,\\
\langle G',B\delta\phi\rangle
&=\langle S'-e,\delta\phi\rangle
 =\delta S-\langle e,\delta\phi\rangle.
\end{aligned}
$$

Consequently

$$
\boxed{\widetilde\delta\widetilde S
 =\left.\delta S\right|_{\widetilde\phi}
 +\left\langle e,
 (\mathrm d\widetilde\phi)B\delta\phi-\delta\phi
 \right\rangle.}                                      \tag{1.1}
$$

For an exactly symmetric fine action the first term is zero. Equation
(1.1) is valid before taking a small-residual limit. It needs neither an
exact stationary solution nor a precomputed exact coarse supercharge.

For a constant-sector density, or for spatial norms with the usual
per-volume normalization, Cauchy--Schwarz and a submultiplicative
coefficient norm give

$$
\frac{\|\widetilde\delta\widetilde S\|}{|\Lambda|}
\le
\frac{\|e\|_2}{\sqrt{|\Lambda|}}
\frac{\|(\mathrm d\widetilde\phi)B\delta\phi-\delta\phi\|_2}
     {\sqrt{|\Lambda|}}.                              \tag{1.2}
$$

Both factors must be bounded. A sharper solver tolerance does not excuse
an unbounded response of the approximate lift. The bound is uniform in
volume whenever these two density bounds are uniform.

## 2. One Picard step in the actual constant SU(2) block

Use the existing constant fields `A_mu`, coarse gluino `chi`, current `j`,
and `d(A)=gamma^mu ad(A_mu)` from [joint_bv.md, Section 5](joint_bv.md#5-the-four-gluino-vertex).
The common factor `|Lambda|/g^2` is retained. The fine physical action is

$$
\frac{g^2 S(A,\psi)}{|\Lambda|}
=\frac12\sum_{\mu<\nu}\|[A_\mu,A_\nu]\|^2
 +\frac12\psi^T C d(A)\psi,
\qquad
\langle j(\psi),A\rangle=\frac12\psi^T C d(A)\psi.
$$

Write its bosonic Yang--Mills derivative explicitly as

$$
E_{g,\mu}(A)=\sum_\nu[A_\nu,[A_\mu,A_\nu]].
$$

The boson and Majorana Gaussian precisions are the existing `6` and `2`.
Start from the coarse fields and take one Picard step:

$$
\widetilde A=A-\frac{E_g(A)+j(\chi)}6,
\qquad
\widetilde\psi=\chi-\frac12d(A)\chi.                   \tag{2.1}
$$

Evaluate the blocked action at this explicit polynomial lift:

$$
\frac{g^2\widetilde S}{|\Lambda|}
=\frac{g^2S(\widetilde A,\widetilde\psi)}{|\Lambda|}
 +3\sum_\mu\|A_\mu-\widetilde A_\mu\|^2
 +(\chi-\widetilde\psi)^T C(\chi-\widetilde\psi).
$$

Use the ordinary reduced SYM transformations on the lifted fields,

$$
\begin{aligned}
\widetilde\delta A_\mu
 &=-\widetilde\psi^T C\gamma_\mu\xi,\\
\widetilde\delta\chi
 &=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
      [\widetilde A_\mu,\widetilde A_\nu]\xi.
\end{aligned}                                        \tag{2.2}
$$

These are explicit polynomial transformations; no stationary equation is
solved exactly. The stripped Euler residuals are

$$
\begin{aligned}
e_A&=E_g(\widetilde A)+j(\widetilde\psi)+6(\widetilde A-A)\\
   &=E_g(\widetilde A)-E_g(A)+j(\widetilde\psi)-j(\chi),\\
e_\psi&=d(\widetilde A)\widetilde\psi+2(\widetilde\psi-\chi)\\
      &=d(\widetilde A)\widetilde\psi-d(A)\chi.
\end{aligned}                                        \tag{2.3}
$$

Equation (1.1) becomes the exactly ordered identity

$$
\begin{aligned}
\frac{g^2\widetilde\delta\widetilde S}{|\Lambda|}
={}&\left\langle e_A,
 \widetilde\delta\widetilde A-\widetilde\delta A\right\rangle\\
&+\left(\widetilde\delta\widetilde\psi
           -\widetilde\delta\chi\right)^TCe_\psi .
\end{aligned}                                        \tag{2.4}
$$

In the first term of each difference, the explicit map (2.1) is
differentiated along (2.2). This is the tangent response of the
approximate lift, not a second independent definition of a supercharge.

## 3. A fully explicit rational bound

Use the sum of absolute Grassmann coefficients, then sum over the fixed
color, direction and spin components. One may use ordinary complex
moduli or their rational upper bound `|Re z|+|Im z|`. Both are
submultiplicative; the latter makes the replay rational. Let `a,f` be
upper bounds for the resulting norms of `A,chi`. These are auxiliary
norm bounds, not rescaled fields or a new color normalization.

The existing SU(2) bracket and Clifford matrices give

$$
\begin{gathered}
\|[A,B]\|\le\|A\|\|B\|,\qquad
\|d(A)\psi\|\le\|A\|\|\psi\|,\\
\|E_g(A)\|\le a^3,\qquad
\|\mathrm dE_g(A)H\|\le3a^2\|H\|,\\
\|j(\chi)\|\le2f^2,\qquad
\|\mathrm dj(\chi)\eta\|\le4f\|\eta\|.
\end{gathered}                                       \tag{3.1}
$$

For example, the first gauge-force inequality follows by summing
`||A_nu||^2 ||A_mu||` over `mu,nu`. The current bound uses its factor
one half and the four matrices `C gamma_mu`, each with one unit entry
in a row and column. The polarized derivative has two such insertions.

The two step bounds from (2.1) are

$$
u=\frac{a^3+2f^2}{6},\qquad v=\frac{af}{2}.
$$

Expanding the trilinear gauge force and bilinear current in (2.3) gives

$$
\begin{aligned}
\|e_A\|&\le3a^2u+3au^2+u^3+4fv+2v^2,\\
\|e_\psi\|&\le uf+av+uv.
\end{aligned}                                        \tag{3.2}
$$

The lifted transformations have bounds

$$
\|\widetilde\delta A\|\le4(f+v)\|\xi\|,
\qquad
\|\widetilde\delta\chi\|\le\frac{(a+u)^2}{2}\|\xi\|.
$$

The second inequality uses
`sum_{mu<nu} ||A_mu|| ||A_nu|| <= ||A||^2/2`.
Differentiating (2.1) explicitly gives

$$
\begin{aligned}
\widetilde\delta\widetilde A-\widetilde\delta A
 &=-\frac16\{\mathrm dE_g(A)\widetilde\delta A
                     +\mathrm dj(\chi)\widetilde\delta\chi\},\\
\widetilde\delta\widetilde\psi-\widetilde\delta\chi
 &=-\frac12\{d(\widetilde\delta A)\chi
                         +d(A)\widetilde\delta\chi\}.
\end{aligned}
$$

Hence (2.4) has the explicit bound

$$
\boxed{\begin{aligned}
\frac{g^2\|\widetilde\delta\widetilde S\|}
     {|\Lambda|\|\xi\|}
\le{}&(3a^2u+3au^2+u^3+4fv+2v^2)
          \left(2a^2(f+v)+\frac{f(a+u)^2}{3}\right)\\
&+(uf+av+uv)
          \left(2f(f+v)+\frac{a(a+u)^2}{4}\right).
\end{aligned}}                                      \tag{3.3}
$$

No unspecified localization constant occurs in (3.3). For **all constant
fields** with `a,f <= 1/20`, its increasing positive polynomial gives

$$
u=\frac{41}{48000},\qquad v=\frac1{800},
\qquad
\frac{g^2\|\widetilde\delta\widetilde S\|}
     {|\Lambda|\|\xi\|}
\le
\frac{9567754578902252201}
     {15288238080000000000000000}
<\frac1{10^6}.                                      \tag{3.4}
$$

The volume cancels exactly because this is the constant sector. The
bound applies to arbitrary finite Grassmann algebras with these norms.
The replay uses dense noncommuting gauge fields and three independent
gluino generators as a concrete evaluation, checks all four spinor
parameter components, and finds four nonzero defects inside (3.4).
This sample probes the one- and three-gluino terms; it is not an
exhaustive coefficient check at higher Grassmann degree. The norm proof
covers those degrees. Setting the tested defects to zero fails.

The residuals in (2.3) start at field degree three. The tangent mismatch
in the spinor starts at degree two, and that in the gauge field at degree
three. Thus (2.4) has no terms through field degree four, while (3.3)
controls the retained higher-degree error for the explicit polynomial
approximation. This does not provide a nonconstant lattice estimate.

## 4. A direct stopping certificate in the same noncommuting sector

The constant branch already computed in `joint_bv.md` obeys

$$
r^3+6r=6h,\qquad \frac{\mathrm d}{\mathrm dr}(r^3+6r)=3r^2+6\ge6.
$$

For every real candidate `r_0`, the mean-value theorem therefore gives

$$
|r_0-r(h)|\le\frac{|r_0^3+6r_0-6h|}{6}.
$$

At `h=1/2` exact rational Newton steps are

$$
\begin{aligned}
r_0&=\frac12,&r_0^3+6r_0-3&=\frac18,\\
r_1&=\frac{13}{27},&r_1^3+6r_1-3&=\frac{10}{19683},\\
r_2&=\frac{63443}{131787},&
|r_2-r(1/2)|&\le\frac{9517450}{6866556061381209}.
\end{aligned}
$$

This is a stopping certificate for the displayed amplitude equation. It
does not claim to control all transverse gauge, ghost or fermion modes.
Those require the corresponding full residual and inverse/response
bounds. The gap estimates of `joint_bv.md` and `flat_background_block.md`
are the relevant inputs near their stated backgrounds.

## 5. Off-stationary BV identity

Use the fine BV action and Gaussian of `joint_bv.md`. Include the
translation ghost's dual in the bracket, as allowed there; include any
other unblocked canonical ghost pairs in the coarse canonical list.
Before eliminating the fine variables, the canonical shear gives

$$
S_{\rm ext}
=S(\phi,\phi^*+B^Tv^*)+G(v-B\phi).
$$

Set the new fine antifields to zero. Write `F` for this restricted
function with `phi` still independent, and evaluate the approximate
coarse action as `tilde S=F(v,v*,tilde phi(v,v*))`.
Use right and left derivatives in the existing canonical BV convention:

$$
e_i^R=F\overleftarrow\partial_{\phi^i},\qquad
e_i^L=\overrightarrow\partial_{\phi^i}F.
$$

Every derivative of `F` below is taken **holding phi fixed**, then
evaluated at `tilde phi`. Chain differentiation gives

$$
\begin{aligned}
\widetilde S\overleftarrow\partial_{v^a}
 &=F\overleftarrow\partial_{v^a}
   +\sum_i e_i^R(\widetilde\phi^i\overleftarrow\partial_{v^a}),\\
\overrightarrow\partial_{v_a^*}\widetilde S
 &=\overrightarrow\partial_{v_a^*}F
   +\sum_j(\overrightarrow\partial_{v_a^*}\widetilde\phi^j)e_j^L.
\end{aligned}
$$

Here `a` ranges over **all coarse canonical pairs**, including retained
rigid ghosts; restricting this sum to blocked physical fields is wrong.
For even actions the half self-bracket is the product of these right
field and left antifield derivatives. Its exact expansion is

$$
\begin{aligned}
\tfrac12(\widetilde S,\widetilde S)_v
={}&\left.\tfrac12(S_{\rm ext},S_{\rm ext})_{v,\phi}
        \right|_{\widetilde\phi,\,\phi^*=0}
 -\sum_i e_i^R\overrightarrow\partial_{\phi_i^*}S_{\rm ext}\\
&+\sum_{a,j}(F\overleftarrow\partial_{v^a})
       (\overrightarrow\partial_{v_a^*}\widetilde\phi^j)e_j^L\\
&+\sum_{a,i}e_i^R
       (\widetilde\phi^i\overleftarrow\partial_{v^a})
       (\overrightarrow\partial_{v_a^*}F)\\
&+\sum_{a,i,j}e_i^R
       (\widetilde\phi^i\overleftarrow\partial_{v^a})
       (\overrightarrow\partial_{v_a^*}\widetilde\phi^j)e_j^L.
\end{aligned}                                        \tag{5.1}
$$

The first term vanishes for an exact fine master action. If a separate
fine regulator already violates the master equation, that term must be
retained. In particular a Fourier projection's Jacobi defect cannot be
discarded by merely solving its projected stationary equation.

For a norm certificate, let `eta` bound the full residual norm, `L` the
induced norm of the **entrywise coefficient-norm majorant** of the lift
Jacobian, `M` the combined norm of all frozen coarse field and antifield
gradients, and `R` the fine-antifield gradient norm. Using all canonical
slots, the sum of the two cross terms is at most `L M eta`, and the last
term is at most `L^2 eta^2/2`: the product
of the field and antifield chain-gradient norms is bounded by half their
sum of squares. Therefore

$$
\left\|\tfrac12(\widetilde S,\widetilde S)_v\right\|
\le
\left\|\left.\tfrac12(S_{\rm ext},S_{\rm ext})_{v,\phi}
               \right|_{\widetilde\phi,0}\right\|
 +\eta(R+LM)+\frac{L^2\eta^2}{2}.                     \tag{5.2}
$$

For local slots use spatial `l2` norms of coefficient norms; divide
gradient/residual norms by `sqrt(|Lambda|)` to obtain a density bound.
Rigid-ghost slots have no spatial label and can have extensive
derivatives. Uniformity of their weighted response bounds must be
established separately; it is not implied by (5.2). Left/right
Grassmann derivative signs do not alter the coefficient majorants.

The accompanying non-Abelian BV replay uses a finite-dimensional SU(2)
invariant model to check all terms in (5.1), including an antifield-
dependent approximate lift. That model is an algebraic control of the
general BV identity, not a replacement for four-dimensional SYM.

## 6. What a solver must certify

An implementable residual certificate records the full Euler residual,
the derivative or tangent-response bound of the approximate lift, and
any pre-existing fine master defect. For a Fourier/Galerkin lift the
residual includes both its retained and omitted modes:

$$
e=\Pi_N e+(1-\Pi_N)e.
$$

The second term contains nonlinear products and tails of the block
kernel; setting it to zero is not a residual estimate. Finite polynomial
products can be evaluated with enough momentum padding, and the remaining
block tails need certified bounds. A small solver residual in the
projected equations alone does not certify a small Ward defect.

This method supplies a quantitative stopping target without assuming
exactly local SUSY transformations or solving Cartan's existence
construction numerically. Extending the explicit constant-sector
certificate to nonconstant fields requires those full spatial residual
and response bounds. Quantum expectation values require the additional
Jacobian, boundary and normalized-insertion control described in the
separate quantum note.

[Physical residual replay](stationary_residual_control.py) ·
[Graded BV residual replay](stationary_bv_residual.py) ·
[Finite-range bounds](finite_range_error_bounds.md)
