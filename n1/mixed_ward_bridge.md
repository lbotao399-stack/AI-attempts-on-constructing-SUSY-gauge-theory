# Analytic bridge for the mixed cubic Ward equation

This calculation concerns the **fixed** cell-blocked operator `D[U]`, its fixed first link derivative, the original `F`-based link variation, and the gauge Hessian and companion variation in [the free gauge construction](blocked_gauge.md). No fermion vertex is replaced by a more convenient vertex. The result below is a cubic action-Ward construction. It does not establish the supercharge commutator algebra, the supersymmetry quantum master equation, or an all-order completion of a newly added cubic gauge term.

This covariance-based Hessian is distinct from the filtered-reconstruction
Hessian in [the upstream gauge action](gauge_block.md). The latter has its
own [mixed Ward proof](mixed_ward.md). The two symbols called `H_g` must not
be interchanged between these constructions.

## 1. Notation and precise scope

Retain `J`, `F`, `Q`, `V`, `t`, `b_0`, `G_reg`, `H_g`, `B_F`, and `R` from the free gauge construction. Transposition at opposite momentum is the analytic continuation of the real-momentum adjoint.

The nonlinear gauge convention is fixed by

$$
U_{xy}^g=g_x^{-1}U_{xy}g_y,\qquad A_{x\mu}=\log U_{x,x+\hat\mu},
\qquad sU_{xy}=U_{xy}c_y-c_xU_{xy}.
$$

Expanding the logarithm gives

$$
s_0A_\mu=q_\mu c,\qquad
s_1A_{x\mu}=\tfrac12[A_{x\mu},c_x+c_{x+\hat\mu}],
\qquad sa=\mathrm dc+[a,c]
$$

for the corresponding continuum connection. This is the same ghost convention as `gauge_measure.md`; the sign of its linear gauge parameter is not independently changed. Define

$$
d(p)=\mathrm i\gamma\cdot p,\qquad
M(p)=p^2\mathbf1-pp^T,
$$

are the continuum Dirac matrix and Maxwell Hessian. The symbol `R_reg` below denotes the regular part of the free **fermion propagator**, including its contact term `1/2`; it is the quantity called `R(p)` in §1 of `blocked_gluino.md`, not the gluino transformation row `R` in `blocked_gauge.md`.

All statements about germs refer to a sufficiently small complex neighborhood of zero momentum. On this neighborhood `Pi`, `Q`, and `t` are nonzero or invertible. Matrix powers with exponent `-1/2` mean their convergent holomorphic power series at the identity. The following additional matrices are completely specified by the existing data:

$$
\begin{aligned}
E_g(p)&=Q(p)^{-1}G_{\rm reg}(p)Q(-p)^{-T},\\
U_g(p)&=[\mathbf1+E_g(p)M(p)]^{-1/2},\\
T_g(p)&=U_g(p)Q(p)^{-1},\\
U_f(p)&=[\mathbf1+\Pi(p)^{-2}R_{\rm reg}(p)d(p)]^{-1/2},\\
T_f(p)&=\Pi(p)^{-1}U_f(p),\\
N(p)&=[J(p)J(-p)^T+p^2\mathbf1]^{-1},\\
s(p)&=t(p)t(-p)+p^2.
\end{aligned}
$$

The use of `T_g,T_f` is a temporary change of variables in the proof. The final lattice fields, their normalization, the original transformations, and the original fermion operator are retained.

**Cubic completion statement.** Suppose a periodic, exponentially local gauge action is supplied whose quadratic Hessian is `H_g`, whose cubic Taylor coefficient is holomorphic on a periodic complex strip, and which is invariant under the standard site gauge transformations at least through cubic order. Under the reconstruction and locality assumptions already stated in the two blocked-kernel proofs, there exist:

- an exponentially local correction to its cubic gauge coefficient, invariant under the **linear** site gauge transformation;
- exponentially local quadratic corrections to the supersymmetry transformations;

such that the mixed two-gluon/one-gluino Ward equation holds off shell and the corrected action remains invariant under the standard site gauge transformations **through cubic order**. The proof is in §§2–9. It uses an explicit local analytic construction at zero and Cartan's theorem B for globalization. It does not select unique global coefficients.

In particular, this statement does not assert that the added cubic coefficient has already been extended to an exactly gauge-invariant function of finite link matrices at all field orders. An initial globally gauge-invariant gauge action and an all-order extension of the added coefficient are separate inputs/tasks.

## 2. An exact identity relating the reconstruction and the repaired block

The existing definitions give

$$
JF=\mathbf1-p^2N,\qquad
JQ=\mathbf1-p^2N-\mathrm iJVp^T.
$$

The two gauge-chain identities are `Jq=i p t` and `Q i p=q b_0`. Therefore

$$
JQp=tb_0p,\qquad
1-tb_0=\frac{p^2}{s}.
$$

Applying the expression for `JQ` to `p` gives

$$
p^2(Np+\mathrm iJV)=\frac{p^2p}{s}.
$$

It follows first off the null cone and then by holomorphy on the whole neighborhood that

$$
Np+\mathrm iJV=\frac p s,
\qquad
\boxed{JQ=\mathbf1-NM-\frac{pp^T}{s}}.
$$

Consequently

$$
JA-Q^{-1}A
=-NM Q^{-1}A-p\frac{p^TQ^{-1}A}{s}.
$$

The first term is a Maxwell-equation term; the second is a gradient. This is an analytic factorization, including at `p^2=0`, rather than an inference from values on null external legs.

## 3. Exact local normal forms of the two kinetic actions

### Gauge field

After the temporary substitution `A=Q a`, the covariance is

$$
Q^{-1}GQ(-p)^{-T}=\frac{\mathbf1}{p^2}+E_g.
$$

The gauge line is proportional to `p`. Multiply the transverse inverse defining `H_g` by `M`. The longitudinal term is killed by `Mp=0`; also `p^TQ(-p)^TH_gQ=0`. This yields

$$
(\mathbf1+ME_g)Q(-p)^TH_gQ=M,
$$

and hence the exact regular identity

$$
Q(-p)^TH_gQ
=(\mathbf1+ME_g)^{-1}M
=M(\mathbf1+E_gM)^{-1}.
$$

The identity follows where the covariance formula is nonsingular and extends holomorphically through zero by the already proved regular formula for `H_g`. Opposite-momentum transposition exchanges `E_gM` with `ME_g`. The matrix power series therefore gives

$$
\boxed{T_g(-p)^TM(p)T_g(p)=H_g(p)},\qquad
T_gq=\frac{\mathrm i p}{b_0}.
$$

### Gluino

The free propagator and its inverse satisfy

$$
\Delta^f=\Pi^2d^{-1}+R_{\rm reg},\qquad
D=(\Pi^2\mathbf1+dR_{\rm reg})^{-1}d.
$$

The Majorana transpose identity also holds for `R_reg`:

$$
R_{\rm reg}(-p)^TC=CR_{\rm reg}(p),\qquad
d(-p)^TC=Cd(p).
$$

Thus

$$
\begin{aligned}
T_f(-p)^TCdT_f(p)
&=\Pi^{-2}C
[\mathbf1+\Pi^{-2}dR_{\rm reg}]^{-1/2}
d[\mathbf1+\Pi^{-2}R_{\rm reg}d]^{-1/2}\\
&=\Pi^{-2}C[\mathbf1+\Pi^{-2}dR_{\rm reg}]^{-1}d\\
&=CD.
\end{aligned}
$$

The temporary fields `a=T_g A`, `psi=T_f chi` consequently have exactly the continuum quadratic actions as holomorphic germs. This statement alone would not identify their supersymmetry transformations; §6 supplies that additional step.

## 4. Explicit field-equation coefficients for the linear maps

For either inverse square root `U`, set `h=U^2(1+U)^{-1}`. This is holomorphic at zero, where `h=1/2`. Direct multiplication gives

$$
\mathbf1-U=hX,\qquad U=(\mathbf1+X)^{-1/2}.
$$

Use subscripts `g,f` to distinguish these two instances. Then

$$
\begin{aligned}
J-T_g
&=(h_gE_g-N)M Q^{-1}
-p\frac{p^TQ^{-1}}s,\\
M Q^{-1}
&=(\mathbf1+ME_g)Q(-p)^TH_g.
\end{aligned}
$$

Every inverse appearing here is invertible at zero. In particular the first line is an explicit decomposition of `J-T_g` into a coefficient times `H_g` and a gradient. On the fermion side,

$$
\boxed{
T_f-\Pi^{-1}\mathbf1
=-\Pi^{-3}h_fR_{\rm reg}
(\Pi^2\mathbf1+dR_{\rm reg})D
}.
$$

This supplies the analytic equation coefficient of the temporary fermion field redefinition, also at the intersection of any number of external characteristic surfaces.

## 5. The fixed fermion vertex, including all reciprocal images

The exact Schur-derivative identity from the original construction is

$$
\bar\chi\,\delta D[A]\chi
=\bar\psi\,\delta\not D[A]\psi
-\bar\psi\,\delta\Pi_A^\dagger D\chi
-\bar\chi D(\delta\Pi_A)\psi.
$$

The last two terms already contain an external lattice equation. At a small external momentum `k`, every nonzero reciprocal image obeys

$$
\psi_l(k)=
[\mathrm i\gamma\cdot(k+2\pi l)]^{-1}
\Pi(k+2\pi l)D(k)\chi(k),\qquad l\ne0,
$$

whereas

$$
\Pi(k)\psi_0(k)=\chi(k)-R_{\rm reg}(k)D(k)\chi(k).
$$

These are equalities, not on-shell replacements. The nonzero-image coefficients are holomorphic in the cell `H^1` sequence norm by the summable bounds in the three-gluino proof. The reconstructed potential and its variations are smooth with bounded support. Multiplication and contraction against this potential are bounded on the required cell norms. Consequently the full convergent image sum can be separated into terms having an explicit external `D chi` and its zero-image term.

When both fermion images are zero, continuum momentum conservation forces the gauge image to be zero as well. Therefore the fixed cubic fermion vertex equals the continuum Yukawa expression

$$
\frac12\psi_r^TC\gamma\cdot[J(p)A(p)]\psi_s,
\qquad r+p+s=0,
$$

plus analytic multiples of the external fermion equations. Here the fermion variables can be taken to be `T_f chi`, using the exact factor in §4.

Replace `J A` by `T_g A` using §4. The transverse difference has an explicit factor `H_g A`. For the gradient part, momentum conservation and `gamma_mu^T C=-C gamma_mu` give the exact identity

$$
\boxed{
\psi_r^TC(\gamma\cdot p)\psi_s
=(\gamma\cdot r\,\psi_r)^TC\psi_s
-\psi_r^TC(\gamma\cdot s\,\psi_s)
}.
$$

Both terms on the right are fermion equations with holomorphic coefficients. Combining these equalities expresses the difference between the fixed lattice Yukawa coefficient and the temporary continuum Yukawa coefficient as

$$
\langle H_gA,\text{quadratic gluino expression}\rangle
+\langle CD\chi,\text{gauge--gluino expression}\rangle.
$$

The coefficient expressions are obtained by the displayed Schur identities, matrix functions, and convergent image sums. No division by an external `p^2` or determinant of `D` occurs in this local argument.

## 6. Retaining the original free supersymmetry transformation

Let `j_mu=psi^T C gamma_mu xi` for the temporary fermion field. The Schur identities in §5 reduce the original link variation to `-F j` plus analytic external-fermion-equation terms. This reduction includes all nonzero reciprocal images.

Since `Q=F-i V p^T`, the gauge-field map obeys

$$
\boxed{
T_gF-\mathbf1
=-h_gE_gM+\mathrm iT_gVp^T
}.
$$

Its action on the current has an explicit fermion-equation factor: `Mj=p^2j-p(p^Tj)`, while

$$
d^2=-p^2\mathbf1,\qquad
p^Tj=-(\gamma\cdot p\,\psi)^TC\xi.
$$

Using the continuum row already fixed in the free construction gives the
explicit coefficients

$$
p^Tj=\mathrm i(d\psi)^TC\xi,\qquad
(Mj)_\mu=-(d\psi)^TC(R_{\rm cont})_\mu\xi,
\qquad (R_{\rm cont})_\mu=-\frac{\mathrm i}{2}
[\gamma\cdot p,\gamma_\mu].
$$

Thus the original variation transported to the temporary variables differs from the continuum gauge-field variation by an analytic fermion-equation term. A longitudinal repair, used in the next section to make the gauge-field map equivariant, adds only a linear gauge transformation.

In matrix-row notation this means that the difference from the continuum row has the form

$$
B_{\rm difference}=dY+\Omega p^T
$$

with holomorphic coefficients, as follows from the explicit current calculation above. The canonical free Ward identity and `p^TM=0` give

$$
d(R_{\rm difference}-YM)=0.
$$

Since `d` is invertible on a nonempty open set, the holomorphic matrix on the right vanishes identically:

$$
R_{\rm difference}=YM.
$$

The paired terms are an equation-trivial symmetry: their two variations of the quadratic action cancel identically by the graded transpose pairing. To fix the Grassmann ordering, write a variation of any even action as `delta S = E_a delta a + delta psi^T E_psi`, using the left fermion derivative in this displayed order. After the Majorana transpose, the pair determined by `Y` has the form

$$
\delta a_\mu=-K_\mu(\xi)^TE_\psi,
\qquad \delta\psi=\sum_\mu K_\mu(\xi)E_{a,\mu},
$$

where `K_mu(xi)` is the Grassmann-odd coefficient column, including the required opposite-momentum transposes. Thus, with the Fourier pairings understood,

$$
\delta S
=-\sum_\mu E_{a,\mu}K_\mu(\xi)^TE_\psi
+\sum_\mu E_{a,\mu}K_\mu(\xi)^TE_\psi=0.
$$

Replace the quadratic variational derivatives in this pair by those of the action through cubic order. The same displayed cancellation holds, adding the required quadratic transformation. Likewise extend the linear gauge piece with the standard quadratic gauge transformation. This keeps the original `B_F,R`; it does not silently replace them by the pulled-back continuum charge.

## 7. A gauge-equivariant analytic cubic germ with the required Hessian

This step is local in momentum and only requires Taylor coefficients through cubic field order.

First repair `T_gq=i p/b_0` to the ordinary continuum gauge chain. The scalar `b_0^{-1}-1` vanishes at zero, so Hadamard's formula gives an explicit holomorphic row `ell` satisfying

$$
\ell(p)q(p)=b_0(p)^{-1}-1.
$$

For example, put `u_mu(p_mu)=q_mu(p)/(i p_mu)`, continued by `u_mu(0)=1`, and take

$$
\ell_\mu(p)
=\frac1{\mathrm i u_\mu(p_\mu)}
\int_0^1
\partial_{p_\mu}[b_0^{-1}-1](\tau p)\,\mathrm d\tau.
$$

The repaired linear map

$$
\widetilde T_g=T_g-\mathrm i p\ell
$$

satisfies `T_tilde_g q=i p` and has exactly the same quadratic action because `Mp=0`.

For the straight-link Wilson map, solve the **right** transport equation

$$
\frac{\mathrm dW(s)}{\mathrm ds}
=W(s)a_\mu(x+s\hat\mu),\qquad W(0)=\mathbf1,
\qquad A_{x\mu}=\log W(1).
$$

The connection law above gives `W(1)^g=g_x^{-1}W(1)g_{x+mu}`. The two Taylor coefficients of this logarithm are

$$
\begin{aligned}
\mathcal W_1(a)_{x\mu}
&=\int_0^1 a_\mu(x+s\hat\mu)\,\mathrm ds,\\
\mathcal W_2(a,a)_{x\mu}
&=\frac12\int_0^1\mathrm ds\int_0^s\mathrm dt\,
[a_\mu(x+t\hat\mu),a_\mu(x+s\hat\mu)].
\end{aligned}
$$

The order of the two entries in the bracket is fixed by `W'=W a`; using `W'=a W` would reverse this quadratic Magnus sign. The linear Fourier symbol is the diagonal matrix `u_mu=q_mu/(i p_mu)`. The inverse germ is explicitly

$$
a^{(1)}_\mu=u_\mu^{-1}A_\mu,\qquad
a^{(2)}_\mu=-u_\mu^{-1}\mathcal W_2(a^{(1)},a^{(1)})_\mu.
$$

Equivalently, its convolution kernel multiplying the ordered bracket `[A_mu(p),A_mu(q)]` at momentum `p+q` is

$$
-\frac{1}{2u_\mu(p+q)u_\mu(p)u_\mu(q)}
\int_0^1\mathrm ds\int_0^s\mathrm dt\,
e^{\mathrm i p_\mu t+\mathrm i q_\mu s}.
$$

The finite integral is entire in the two momenta, and the three `u_mu` factors are nonzero in a neighborhood of zero. Thus this inverse coefficient is holomorphic, including when an individual momentum component vanishes. The resulting continuum connection germ transforms under the standard site gauge law to this order by exact endpoint covariance and uniqueness of this perturbative inverse.

The relative linear map from this connection germ to the desired one is

$$
L(p)=\widetilde T_g(p)\,\operatorname{diag}(u_\mu(p_\mu)),
\qquad L(p)p=p,\qquad L(0)=\mathbf1.
$$

Each row of `L-1` therefore factors through curvature. An explicit analytic homotopy is

$$
K_{\mu;\rho\nu}(p)
=\int_0^1\tau\left[
\partial_{p_\rho}(L-\mathbf1)_{\mu\nu}
-\partial_{p_\nu}(L-\mathbf1)_{\mu\rho}
\right](\tau p)\,\mathrm d\tau.
$$

It is antisymmetric in `rho,nu`. Differentiating `(L-1)p=0` and integrating the radial derivative gives

$$
\sum_\rho p_\rho K_{\mu;\rho\nu}(p)
=(L-\mathbf1)_{\mu\nu}(p).
$$

Consequently the linear curvature correction `K_{mu;rho nu} F_{rho nu}/(2i)` has precisely the desired linear symbol. Expand `K` in its convergent Taylor series, replace its derivatives by covariant derivatives in a fixed ordering, and replace the linear curvature by the non-Abelian curvature. This is an adjoint-valued correction to a connection, so its gauge covariance is an identity. Through quadratic field order its Fourier coefficients are holomorphic: a term of derivative degree `n` has at most `n` placements of the one connection insertion, and its momentum bound is a constant times `n (|p|+|q|)^{n-1}`. There are `binom(n+3,3)` four-variable multi-indices of total degree `n`. Cauchy bounds for the Taylor coefficients therefore give a convergent geometric series with a polynomial factor on a smaller polydisc. The term using the quadratic part of the curvature obeys the same bound without the insertion factor `n`. Thus no formal, divergent derivative expansion is being used at this field order.

Compose this connection redefinition with the inverse Wilson germ. Evaluating the continuum Yang--Mills action gives a gauge-invariant cubic germ with Hessian exactly `H_g`. Its difference from the continuum cubic action written with the linear field map is an explicit quadratic-equation term, supplied by the quadratic part of this connection redefinition.

The fixed fermion cubic coefficient differs from the continuum Yukawa coefficient by the analytic equation terms in §5. Those terms are generated by quadratic field redefinitions of types `chi chi` in the gauge field and `A chi` in the gluino. Pulling back the continuum action and its supersymmetry transformation by these redefinitions therefore supplies a local mixed Ward solution. Finally apply §6 to retain the original free transformation. Extract its `A chi` gauge variation and its `AA` gluino variation for this mixed equation; any generated `chi chi` gluino variation belongs to the separate three-gluino channel and need not replace the previously chosen solution there. The cubic gauge germ is invariant under the standard link gauge transformation, and the fixed fermion vertex is gauge covariant independently; both use the same free action.

## 8. Local solvability at every other real momentum pair

Let the supplied periodic gauge action have cubic coefficient `S_3,g^0`, and let

$$
W_0=\left.\delta_0(S_{3,g}^0+S_{3,f})\right|_{AA\chi}.
$$

If the fermion momentum is nonzero on the real torus, its `D` is invertible. This gives an immediate holomorphic equation factorization in a neighborhood of that point.

The remaining case has fermion momentum zero and two opposite, nonzero gauge momenta. At either gauge momentum choose an index `j` for which `q_j` is nonzero. The principal minor of `H_g` obtained by deleting row and column `j` is invertible at that real point: `H_g` is positive of rank three and its kernel is exactly `q`. It remains invertible nearby. Subtract `q A_j/q_j` from a polarization. The remaining three components are explicitly recovered from `H_g A` using this minor. Doing this on both gauge legs writes the Ward tensor as analytic gauge-equation terms plus its double-longitudinal coefficient.

The Yukawa part of that last coefficient is zero because `Rq=0` on either varied gauge leg. The gauge part is controlled by the ordinary cubic gauge Noether equation. Write `g_0(c)` and `g_1(A,c)` for the linear and field-linear terms of the actual standard link gauge transformation; `g_0(c)=q c` and `g_1(A,c)=[A,c_x+c_y]/2` in the chosen convention. If `V_3` is the polarized cubic gauge coefficient, polarization of that Noether equation gives

$$
\begin{aligned}
V_3(A_r,A_p,g_0(c_q))
&=-\langle H_g(r)A_r,g_1(A_p,c_q)\rangle\\
&\quad-\langle H_g(p)A_p,g_1(A_r,c_q)\rangle.
\end{aligned}
$$

Set `A_p=g_0(c_p)`. The second term vanishes identically. Insert the original supersymmetry variation in the `r` leg of the first term. Its matrix factor is `B_F(r)H_g(r)=D(r)R(r)`, hence it is an explicit fermion-equation term. This is an identity on a neighborhood, not just the assertion that the coefficient vanishes at the single real point `r=0`.

Thus `W_0` is in the analytic equation module at every nonzero real momentum pair without changing the cubic gauge coefficient there.

## 9. Global cubic completion and its limits

Near the zero pair, §7 supplies a local cubic gauge correction and quadratic transformations. Because its gauge Hessian agrees with that of the supplied gauge action, the difference of their cubic coefficients is invariant under the **linear** gauge transformation. At every other real pair §8 supplies a local solution with zero gauge correction.

To glue the solutions, use one matrix of holomorphic functions whose unknown coefficient tensors are the cubic gauge correction, the `A chi` gauge variation, and the `AA` gluino variation. Its target rows comprise both:

1. the linear gauge variation of the cubic gauge correction, required to be zero;
2. the mixed supersymmetry Ward tensor, required to be `-W_0`.

Use ordered labeled external slots. The source contains one common ordered cubic gauge tensor, and separate variation tensors for every ordered output/input choice of the `A chi` and `AA` variations. The target has separate rows for every fermion or ghost slot choice. Thus the one gauge-action tensor is shared by its three varied-leg rows, whereas the variation-slot tensors can be solved independently before permutation symmetry is imposed. The map is linear over the sheaf of holomorphic functions; it does not evaluate unknown coefficient functions at permuted momenta. Near zero the actual local action and transformation germs solve all rows simultaneously. Away from zero the common gauge correction is zero and the variation tensors supply the factorizations independently. Spin, direction, color, and parameter labels have finite dimension, so the source and target are finite free sheaves. The kernel and image are coherent.

Compactness of the real momentum torus and the local factorizations above give a sufficiently small product of eight complex annuli on which the target is a section of the image. This product is Stein. Cartan's theorem B kills the first cohomology of the kernel, giving a global holomorphic preimage. Average over the finite permutations of labeled external legs on a smaller common strip to obtain an actual action coefficient and quadratic variations; the source tensor and equations are permutation equivariant.

Reality averaging must include the spin representation: coefficientwise conjugation while keeping complex chiral gamma matrices fixed would not suffice. Use the established antiunitary `J_spin v=(C gamma_5)^{-1} bar v` on both gluino and supersymmetry-parameter slots, together with opposite-momentum conjugation and ordinary reality on gauge/color slots. Writing its matrix part as `B_spin=(C gamma_5)^{-1}`, the exact identities are

$$
B_{\rm spin}\overline{B_{\rm spin}}=-\mathbf1,
\quad B_{\rm spin}^TCB_{\rm spin}=\overline C,
\quad B_{\rm spin}^TC\gamma_\mu B_{\rm spin}
=\overline{C\gamma_\mu}.
$$

Every tensor here has either zero or two spin slots, including the parameter and output slots. The simultaneous operation is therefore an involution and intertwines the coefficient equations. Averaging a solution with its image imposes the physical reality condition. Averaging over global `SU(2)` imposes color invariance. On a smaller closed strip the resulting coefficients are bounded. Fourier contour shifts give exponential decay in the two independent relative lattice positions.

This proves the cubic completion statement in §1. The new mixed variations have types `A chi` and `AA`; they vanish at `A=0`, so the independently constructed pure three-gluino correction is retained. The gauge correction affects only the mixed channel. Together, the two results give the action Ward equation through cubic field order for the same free data and the same fixed fermion vertex.

The gluing theorem provides existence, not unique coefficient choices or an implementation of a global kernel evaluator. The argument does **not** identify the new cubic gauge correction with a separately curl-factorized tensor, and does **not** assume that linear gauge invariance automatically gives an all-order non-Abelian completion. Gauge covariance of the supersymmetry algebra, commutator closure, higher field orders, and the supersymmetry quantum master equation remain additional questions.

## 10. Exact checks and their role

Run

~~~sh
python3 -I -B n1/mixed_ward_bridge.py
python3 -I -B n1/mixed_ward_continuum.py
python3 -I -B n1/blocked_dirac.py
~~~

The bridge replay checks `JQ`, the gauge kinetic congruence, the exact gauge-EOM/gradient decomposition, and the original-`F` transformation identity on a dense noncommuting rational fiber. It checks the Majorana congruence with contact term `1/2` and an exact algebraic principal square root. A further reciprocal-image fiber is evaluated directly at `(t,0,0,i t)`, retaining the zero-image Dirac singularity while checking that the shifted image and longitudinal Yukawa insertion have explicit equation factors.

These finite checks do not evaluate or truncate Craig's reconstruction. The continuum mixed-Ward replay checks the full Clifford identity in eight unrestricted momenta, and the existing Schur replay differentiates both the kinetic operator and the covariant cell average. Convergence and locality of the full image sums and the global existence assertion follow from the analytic argument above, not from these finite fibers.
