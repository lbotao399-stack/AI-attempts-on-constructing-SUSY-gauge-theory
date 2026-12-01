# Classical stationary blocking with the full supersymmetry algebra

Prepared by Codex; independently derived and checked against repository base
`94ee92aff3fed66efdfbf133fa4e779945c7138a`.

This is a checked algebraic construction of a **different, fully blocked tree
action**. It does not prove the quartic Ward identity of the presently fixed
`gauge_block.md` action. The latter evaluates a continuum curvature action on a
reconstructed connection; it never stationarily eliminates a fine gauge field.

## 1. Precise algebraic theorem

Let `S_BV` be an even, ghost-number-zero classical master action. It includes all
gauge ghosts, the constant commuting supersymmetry ghosts, the anticommuting
translation ghosts, and their antifields. A gauge-fixing canonical transformation
may already have been made. The theorem is exact in finite dimensions. In field
theory it is an order-by-order statement provided the displayed inverses and
multilinear compositions exist in the specified function spaces.

Write the dynamical continuum fields collectively as `phi`; retain the rigid
ghosts and their antifields throughout. Let `B(phi)` be an even, ghost-number
preserving blocking map. It may be nonlinear; the formulas below reduce to an
ordinary matrix `B` for a linear cell average. Add coarse-shaped Gaussian noise
`eta`, with the same parities and ghost numbers as the coarse fields, together
with its canonical antifields. Choose a nondegenerate even quadratic noise action

$$
S_{\mathrm{noise}}(\eta)=\tfrac12\langle\eta,\alpha\eta\rangle .
$$

The pairing is graded symmetric: its matrix is symmetric on even variables and
antisymmetric on odd variables. Fields of opposite ghost number are paired, in
particular ghost noise with antighost noise. There is no noise-antifield term.
Consequently the noise has zero BRST variation and its antifields map to its
equations; the Gaussian BV complex is acyclic. The direct-sum action satisfies

$$
(S_{\mathrm{BV}}+S_{\mathrm{noise}},
 S_{\mathrm{BV}}+S_{\mathrm{noise}})=0.
$$

Make the invertible change of configuration variables

$$
x=B(\phi)+\eta,\qquad y=\phi.
$$

Its cotangent lift is canonical. For covectors written on the left, preservation
of the canonical one-form reads

$$
\phi^*\,\mathrm d\phi+\eta^*\,\mathrm d\eta
=\big(\phi^*-x^*\,\mathrm DB_y\big)\,\mathrm dy+x^*\,\mathrm dx.
$$

Thus `eta*=x*` and `phi*=y*+x* DB_y`. In dual-map notation the transformed master
action is

$$
\widetilde S(x,x^*;y,y^*)
=S_{\mathrm{BV}}\big(y,y^*+(\mathrm DB_y)^*x^*\big)
+\tfrac12\langle x-B(y),\alpha[x-B(y)]\rangle .
$$

All signs in the dual map are fixed by the canonical one-form. It is not an
ungraded matrix transpose when the displayed ordering is changed.

Use the fine Lagrangian `y*=0`. Suppose the fine field equation

$$
\frac{\partial\widetilde S}{\partial y}(x,x^*;y,0)=0
$$

has its unique formal solution `y=y(x,x*)` near the vacuum. Invertibility of the
fine quadratic Hessian is sufficient for this formal solution; no claim of
convergence of its full field series is needed. Define

$$
S_{\mathrm{eff}}(x,x^*)
=\widetilde S(x,x^*;y(x,x^*),0).
$$

**Conclusion.** The full coarse classical master equation holds:

$$
\boxed{(S_{\mathrm{eff}},S_{\mathrm{eff}})=0.}
$$

**Proof.** Derivatives of the substituted saddle vanish by its stationary
equation, so every residual derivative of `S_eff` equals the corresponding
partial derivative of `tilde S` at the saddle. The full antibracket splits into
the residual bracket and the fine bracket. Every term of the fine bracket
contains a derivative with respect to `y`, which vanishes at that saddle.
Therefore

$$
(S_{\mathrm{eff}},S_{\mathrm{eff}})_{\mathrm{residual}}
=\left.(\widetilde S,\widetilde S)_{\mathrm{residual}}\right|_{\mathrm{saddle}}
=-\left.(\widetilde S,\widetilde S)_{\mathrm{fine}}\right|_{\mathrm{saddle}}
=0.
$$

Rigid ghosts and their antifields belong to the residual bracket. Dropping them
would remove the translation/gauge terms of the supersymmetry algebra rather
than proving closure.

For the field-theory application, formal order includes the retained rigid
ghost parameters. The fine Hessian used for the inverse is evaluated at zero
rigid ghosts. Terms quadratic in dynamical fields but containing a rigid ghost
are interaction vertices with that ghost as an additional external leg.
Consequently every fixed total order contains finitely many trees; there is
no analytic inversion at a nonzero numerical commuting supersymmetry ghost.

## 2. Majorana normalization and signs

In the repository's conventions `C^T=-C`, and the Majorana kinetic operator
satisfies `K^T C=C K` as a position-space operator. For a spin-independent linear
cell average `Pi`, use precisely

$$
\tfrac12\psi^TC K\psi
+(\chi-\Pi\psi)^TC(\chi-\Pi\psi).
$$

This is Gaussian noise with matrix `2C`. Left Grassmann differentiation gives

$$
(K+2\Pi^\dagger\Pi)\psi=2\Pi^\dagger\chi.
$$

Substitution, with Grassmann ordering retained, gives

$$
\boxed{
S_{\mathrm{eff},2}^{\mathrm{fermion}}
=\tfrac12\chi^TC
\left[2-4\Pi(K+2\Pi^\dagger\Pi)^{-1}\Pi^\dagger\right]\chi .}
$$

This is the repository's blocked gluino kernel, with `K=not D` on a prescribed
background. The full construction additionally solves the fine gauge equation.

A sign check requiring only two odd variables is useful. With nonzero even `k`
and independent odd sources `j_1,j_2`,

$$
S=k u_1u_2+j_1u_1+j_2u_2,
\quad u_1=-j_2/k,\quad u_2=j_1/k,
\quad S_{\mathrm{stat}}=-j_1j_2/k.
$$

For the antisymmetric matrix
`K=((0,k),(-k,0))`, this equals `+j^T K^{-1}j/2`. An ordinary bosonic
completion-of-the-square sign applied blindly to the raw fermionic matrix would
give the wrong answer.

## 3. Quartic action: the missing connected tree

Work first with vanishing antifields. Shift the fine variables by their linear
free stationary lift and denote the remaining fine displacement by `u`. Let
`H(u,v)` be the nondegenerate, even, graded-symmetric fine Hessian bilinear, and
let `V_3,V_4` be the cubic and quartic terms of the full augmented action.
At the free lift define the even linear functional

$$
J(u)=\left.\frac{\mathrm d}{\mathrm dt}
V_3(y_1+t u,x)\right|_{t=0}.
$$

Define `H^{-1}J` intrinsically by
`H(H^{-1}J,u)=J(u)`; this specifies all graded signs. The quadratic correction
to the fine saddle is `u_2=-H^{-1}J`. Homogeneous expansion gives the exact
degree-four identity

$$
\boxed{S_{\mathrm{eff},4}
=V_4(y_1,x)-\tfrac12J(H^{-1}J).}
$$

Indeed the three degree-four terms are
`V_4`, `J(u_2)`, and `H(u_2,u_2)/2`; their last two contributions sum to the
displayed negative half. This includes every species in the fine Hessian and
therefore all quartic channels. It is the connected tree with two cubic vertices
and one fine propagator.

For four external coarse gluinos, first eliminate the Gaussian fine gluino at a
fixed fine connection. Write its resulting bilinear as
`chi^T C D[a] chi/2`. At zero coarse gauge field, the derivative with respect to
an even fine gauge displacement `b` is the even source

$$
J_{\chi\chi}(b)=\tfrac12\chi^TC\,\delta D[b]\,\chi.
$$

It includes both variations of the continuum kinetic operator and variations of
the fermion blocking map when that map is covariant. With `H_g^fine` the fine
gauge Hessian (not the coarse `H_g` in `gauge_block.md`),

$$
\boxed{S_{\mathrm{eff},\chi^4}
=-\tfrac12J_{\chi\chi}\big((H_g^{\mathrm{fine}})^{-1}J_{\chi\chi}\big).}
$$

This bosonic inverse has the usual negative sign. Omitting it omits fine gauge
exchange. There is no claim that it is a nonzero obstruction for the existing
regulator without calculating the associated Ward tensor.

For a linear block and a microscopic transformation with linear and quadratic
field parts `delta_0,delta_1`, the same recursion gives actual coarse
transformation coefficients. Write `y_1` for the free fine lift, and let the
following derivatives act on fine fields with their graded order retained:

$$
y_2=-H^{-1}(\partial_y V_3)(y_1),\qquad
y_3=-H^{-1}\big[(\partial_y^2V_3)(y_1)y_2
 +(\partial_yV_4)(y_1)\big].
$$

The induced linear, quadratic and cubic transformations are

$$
\begin{aligned}
\delta_{\mathrm{eff},0}x&=B\,\delta_0 y_1,\\
\delta_{\mathrm{eff},1}x&=B\,[\delta_0 y_2+\delta_1(y_1)],\\
\delta_{\mathrm{eff},2}x&=B\,[\delta_0 y_3
 +(\mathrm D\delta_1)_{y_1}y_2].
\end{aligned}
$$

These are coefficients of the full BV construction, with all gauge-fixing and
ghost contributions included. No inverse of a massless coarse kinetic operator
occurs. If the microscopic variation contains higher homogeneous parts, those
parts are added by the same substitution.

## 4. First antifield-quadratic term and open algebra

Now hold coarse fields fixed and expand in coarse antifields about the fully
interacting zero-antifield saddle `y_0(x)`. The fine Hessian here is the Hessian
at this saddle, expanded formally if necessary. Let `F_1(y)` and `F_2(y)` denote
the terms of `tilde S(x,x*;y,0)` of antifield degrees one and two. Let the fine
linear functional `J_1` be the derivative of `F_1` with respect to `y` at `y_0`.
The same stationary expansion proves

$$
\boxed{
(S_{\mathrm{eff}})_{[1]}=F_1(y_0),\qquad
(S_{\mathrm{eff}})_{[2]}=F_2(y_0)-\tfrac12J_1(H^{-1}J_1).}
$$

For a microscopic off-shell action linear in dynamical antifields, `F_2=0`.
Its blocked action need not be linear in antifields. The second term records the
dependence of the fine saddle on coarse antifields and supplies the first
equation-of-motion contribution to the coarse algebra.

For an entirely convention-fixed expression, take the canonical antibracket

$$
(F,G)=
F\frac{\overleftarrow\partial}{\partial x^i}
\frac{\overrightarrow\partial G}{\partial x_i^*}
-F\frac{\overleftarrow\partial}{\partial x_i^*}
\frac{\overrightarrow\partial G}{\partial x^i},
\qquad QF=(S_{\mathrm{eff}},F).
$$

Let `Q_0` be the vector field induced on `x*=0`, and include rigid ghosts among
the residual `x`. Since `Q^2=0`,

$$
Q_0^2x^i=
-\left.\left(S_{\mathrm{eff}},x_j^*\right)\right|_{x^*=0}
\left.\frac{\overrightarrow\partial}{\partial x_j^*}
\left(S_{\mathrm{eff}},x^i\right)\right|_{x^*=0}.
$$

The first factor is the coarse field equation. The second is determined by the
antifield-quadratic term above. This establishes closure modulo the equations
with the correct retained gauge and translation ghost operations. The higher
antifield terms encode the higher compatibility identities, also consequences
of the same master equation.

## 5. Locality and scope

The stationary theorem alone is algebraic. To deduce exponential locality one
must establish a volume-uniform exponential bound for the fine inverse and
boundedness of each multilinear composition at a fixed field/antifield order.
At that order the recursion contains finitely many trees. Their finite-range
vertices and exponentially decreasing internal kernels give exponential decay
between separated external supports, with constants and an exponential rate
allowed to depend on the order. No convergence of the sum over all orders is
implied. Derivative vertices require Sobolev bounds in addition to off-diagonal
operator-norm bounds; a spectral gap alone is insufficient to justify arbitrary
coincident field products.

No relation `B Q=Q_coarse B` is used. This matters because the ordinary cell
average does not intertwine a derivative-dependent supersymmetry with a fixed
naive lattice supercharge. The effective transformation is obtained from the
antifield coefficient at the stationary lift, and the higher antifield terms
carry its open algebra. In particular this construction does not establish the
native finite compact `SU(2)` link gauge action of the existing repository. A
linear block of Lie-algebra-valued continuum potentials yields coarse Lie-algebra
coordinates with a transferred gauge symmetry. A nontrivial all-topology link
completion is additional work.

The conclusions are classical and formal around the trivial vacuum. They do
not supply a quantum master equation, renormalized loop integrals, reflection
positivity, a nonperturbative lattice measure, convergence of the field series,
or a supersymmetric continuum limit.

## 6. Attribution and verified source locations

The preservation of the master equation under BV pushforward is standard, not
a new theorem of this project. The elementary stationary proof above is its
tree-level specialization. Verified source: P. Mnev, *Lectures on
Batalin-Vilkovisky formalism and its applications in topological quantum field
theory*, [arXiv:1707.08096](https://arxiv.org/abs/1707.08096), §4.7, Theorem 4.87,
Definition 4.88 and Corollary 4.89; §5.1.2 discusses transferred tree operations.
The exact [PDF](https://arxiv.org/pdf/1707.08096) has these results on printed
pages 100–102 and the tree expansion on printed page 134. The quantum statement
in that source presupposes a well-defined input measure and quantum master
action; those hypotheses have not been established here for continuum SYM.

W. Bietenholz, *Exact Supersymmetry on the Lattice*,
[arXiv:hep-lat/9807010](https://arxiv.org/abs/hep-lat/9807010), already uses
perfect-action blocking for a supersymmetric Wess–Zumino model.

G. Bergner, F. Bruckmann and J. M. Pawlowski, *Generalising the
Ginsparg–Wilson relation: Lattice Supersymmetry from Blocking Transformations*,
[arXiv:0807.1110v2](https://arxiv.org/html/0807.1110v2), Eq. (15) is the additional
intertwining condition for their naive blocked linear symmetry. Their Eq. (20)
is the general blocked symmetry relation; §II.3 explains why locality and the
correct low-momentum symmetry remain essential; §VI.3 discusses higher field
orders. The present derivation does not assume their Eq. (15), because it keeps
the full effective BV action instead of requiring a fixed naive linear
transformation on the averaged fields.
