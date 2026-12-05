# Actual overlap blocking and exact all-source axial transport: C05 and C06

Author: ChatGPT GPT-6 Astra Pro `/root/overlap_uv20`. Human operator:
Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai. Task #305;
route `adjoint_overlap`. Exact input main:
`cb21183508cb783bdaf09cd3ba66e7a25328bf19`.

This applies a specified physical block to the complete overlap measure.
It does not import another regulator's proof credit. The original positive
quadratic exponent, charge matrix, Berezin orientation, all fine links and
every Grassmann coefficient are retained. The proposed complete gates are
exactly C05 and C06; neither a fine inverse nor an induction bound is claimed.

## 1. Existing notation, physical dilation and the actual gauge map

Use `D=overlap`, `D_m=m+(1-m)D`, `C=spinJ^{-1}chir`, `lambda`, and the
ordered Berezin integral of [measure_and_chiral.md](measure_and_chiral.md).
In particular, the microscopic exponential is **plus**
`lambda^T C D_m lambda/2`. It is never replaced by the minus convention
of the earlier Wilson packet. `Pf(C)=1` on each complete lattice with even
temporal extent.

Use the already defined physical block notation `Q`, `chi`, `K`, `b`, and
`c_b` from the pinned
[Wilson block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/exact_blocking.md),
but prove its hypotheses for the present measure and its actual sign below.
For `j` steps choose the fine periods divisible by `3^j`, with the final
spatial periods at least two and the final temporal period even and at least
two. Thus every retained lattice still obeys the prescribed thermal
boundary condition. This specifies a permissible refining sequence, without
removing a field or a topological component at any chosen cutoff.

Partition fine sites into `3X+{0,1,2}^4`. Parallel transport each of the
81 complete spinors to the root `3X` along the increasing-coordinate tree,
and put coefficient `1/9` on every transported spinor. The resulting `Q`
uses real orthogonal adjoint matrices, acts trivially on spin, and has
disjoint cell supports. Directly,

\[
\begin{aligned}
QQ^\dagger&=81\left(\frac19\right)^2 1=1,
&Q^\dagger&=Q^T,\\
QC^{-1}Q^T&=C^{-1},
&Q\,\mathrm{chir}&=\mathrm{chir}\,Q.
\end{aligned}
\]

The `C` and `chir` on each side act on that side's full site-spin-color
space. For lattice spacing `a`, `lambda=a^{3/2}lambda_physical`. The
dimensionless coarse field at spacing `3a` has mean

\[
\frac{Q\lambda}{\sqrt3}
=\frac1{9\sqrt3}\sum_{x\in\mathrm{cell}(X)}
 \operatorname{Ad}(U_{3X\leftarrow x})\lambda_x
=\frac{3^{3/2}}{81}\sum_{x\in\mathrm{cell}(X)}
 \operatorname{Ad}(U_{3X\leftarrow x})\lambda_x.
\]

The last equality is `3^{3/2}/81=sqrt(3)/27=1/(9 sqrt(3))`. All four physical
dimensions enter the averaging factor 81. The root paths within fundamental
cells avoid the temporal seam; a winding coarse hop retains precisely the
original antiperiodic fermion sign. Fundamental center signs do not occur
in adjoint transports.

Each coarse positive gauge link is the ordered product of its three fine
links. At fixed coarse link solve the **last** link as

\[
U_3=(U_1U_2)^{-1}U_{\rm coarse}.
\]

Left and right Haar invariance make this change of variables have unit
Jacobian. The selected last links for different coarse edges are distinct.
There are 324 positive fine links and four solved links per coarse cell,
leaving 320 independent reference Haar variables. Hence the exact fine
reference measure disintegrates into normalized coarse Haar measure and
normalized fiber Haar measure. The reference fibers factor by cells; the
physical weighted fibers generally do not.

Every coarse SU(2) configuration has a reference fiber. No coarse plaquette
cap is imposed. Keep **inside** that fiber the original full factor

\[
\prod_pW_\beta(U_p)\,
\exp\!\left(\frac12\lambda^TCD_m(U)\lambda\right),
\]

including the smooth positive-type factor in `W_beta`, the literal overlap
functional calculus and its weighted zero extension outside the original
admitted support. Do not evaluate a new bare overlap operator at a rough
coarse field and substitute it for the image density.

## 2. The normalized full Majorana kernel, in the plus convention

For `V_c` coarse sites define the actual kernel

\[
K(\chi,\lambda;U)=3^{-6V_c}
\exp\!\left[
 \frac32\left(\chi-\frac{Q\lambda}{\sqrt3}\right)^TC
                \left(\chi-\frac{Q\lambda}{\sqrt3}\right)\right].
\]

There are `12V_c` coarse Grassmann coordinates. Translation in all of them
and the existing ordered convention give, coefficientwise in `lambda`,

\[
\int d\chi\,K
=3^{-6V_c}\operatorname{Pf}(3C)
=3^{-6V_c}3^{6V_c}\operatorname{Pf}(C)=1.
\]

No new normalization of a physical action or source has occurred: this is
an exactly normalized integration kernel inserted as the identity.
Its centered Grassmann covariance has the sign

\[
\langle(\chi-Q\lambda/\sqrt3)
        (\chi-Q\lambda/\sqrt3)^T\rangle_K
=-\frac13 C^{-1}.
\]

For example, with a two-coordinate skew block `A_{12}=a`, the plus Gaussian
is `1+a z_1 z_2`; its normalized `z_1 z_2` coefficient is `1/a`, equal to
`-A^{-1}_{12}`. This fixes the sign before any composition or Ward formula.

For an arbitrary original ordered polynomial `O(U,lambda,eta)`, retain its
entire exterior algebra and define the coarse density by the actual integral

\[
\int_{\operatorname{fiber}(U_{\rm coarse})}dU_{\rm free}
\int d\lambda\;K(\chi,\lambda;U)
 \prod_pW_\beta(U_p)
 e^{\lambda^TCD_m(U)\lambda/2}\,O(U,\lambda,\eta).
\]

Integrating `chi` and coarse Haar variables recovers the original integral
of every coefficient of `eta`, by the normalized kernel and exact Haar
disintegration. Each coefficient is a finite compact integral of an ordinary
polynomial coefficient, so finite-dimensional Fubini applies. This includes
gauge-dependent source rows, every zero-mode saturation, and coarse links
outside any naive admissible coarse domain. No vacuum Pfaffian, coarse
propagator or fine propagator is divided out.

At fixed fine gauge field the original fermion density is Gaussian, but its
fiber integral is generally a full non-Gaussian coarse density. Every
generated even degree is retained. For odd spectators the corresponding
odd density is retained until the final integration as well.

## 3. Actual repeated gauge and fermion composition

At every subsequent step apply the same normalized kernel to the **entire
previous density**, with all interactions and source tags left in it. Haar
coordinates are again solved along the actual ordered products of the
previous links. Associativity gives the original fine ordered edge product
of length `3^j`. Every nested coordinate change has Jacobian one, and
probability-Haar Fubini integrates all intermediate unsolved links. Thus the
iterated fibers are exactly the direct full fine fiber over the final ordered
edge products, in the corresponding Haar coordinates. This equality holds
for each fixed final coarse configuration, including physically empty fibers.

Let `b=3^j` and let `Q_b` denote the product of the **actual successive**
averages, all evaluated on those ordered link products. Its path to a fine
site is the concatenation of the corresponding coarse tree paths and fine
tree paths. This hierarchical path is not silently replaced by another
root path with different curvature transport. Each fine site has coefficient
`9^{-j}=b^{-2}` and exactly one such path. Therefore

\[
Q_bQ_b^\dagger=1,\qquad
Q_bC^{-1}Q_b^T=C^{-1},\qquad
Q_b\mathrm{chir}=\mathrm{chir}\,Q_b.
\]

For two consecutive blocks the actual average is the matrix product of
their two averages. Coisometry follows by inserting the inner product
`Q_bQ_b^dagger=1`; charge compatibility follows by inserting
`Q_bC^{-1}Q_b^T=C^{-1}`. Their actual parallel-transport products give the
same equality entry by entry. No flat-background assumption is made.

The accumulated centered covariance is `-c_b C^{-1}`, with

\[
\begin{aligned}
c_1&=0,&c_3&=\frac13,\\
c_{3b}&=\frac13+\frac{c_b}{3},&
c_b&=\frac13\sum_{r=0}^{j-1}3^{-r}
     =\frac{1-3^{-j}}2=\frac{1-b^{-1}}2.
\end{aligned}
\]

The exact repeated kernel for `b>1` is

\[
K_b(\chi_b,\lambda;U)=c_b^{6V_b}
\exp\!\left[
 \frac1{2c_b}(\chi_b-b^{-1/2}Q_b\lambda)^TC
                         (\chi_b-b^{-1/2}Q_b\lambda)\right].
\]

Its scalar integral is
`c_b^{6V_b} Pf(C/c_b)=1`. Its mean is the physical factor
`b^{-1/2}Q_b lambda`. The covariance recurrence can also be checked directly:
the next mean transmits covariance `-c_b C^{-1}/3`, while its independent
kernel adds `-C^{-1}/3`. Gaussian integration is on all intermediate
coordinates and proves the displayed equality of full terminating
polynomials. Its proof depends only on these kernel Gaussians, never on a
Gaussian form of the physical density to which they are applied.

There is an explicit contact formula when sources occur at several retained
scales. At fixed fine links write the kernel noise at scale `3^i` as
`zeta_i=chi_i-3^{-i/2}Q_{3^i}lambda`. For every pair of retained scales,

\[
\langle\zeta_i\zeta_j^T\rangle
=-c_{3^{\min(i,j)}}3^{-|i-j|/2}
 C_i^{-1}Q_{3^i}Q_{3^j}^{\dagger}.
\]

For `i<=j`, noise at `i` propagates by the later mean matrix
`3^{-(j-i)/2}Q_{3^j}Q_{3^i}^{dagger}`; later independent noises have zero
cross covariance. This gives the formula. For `i>j`, skew transposition and
charge compatibility give the same displayed expression. All original
spectator source tags are independent of these kernel noises.

For left-placed odd sources `eta_i^T F_i chi_i`, integrating the kernel chain
therefore gives the exact source polynomial

\[
\begin{aligned}
\exp\Bigg[&\sum_i\eta_i^TF_i3^{-i/2}Q_{3^i}\lambda\\
&+\frac12\sum_{i,j}c_{3^{\min(i,j)}}3^{-|i-j|/2}
 \eta_i^TF_iC_i^{-1}Q_{3^i}Q_{3^j}^{\dagger}F_j^T\eta_j\Bigg].
\end{aligned}
\]

The plus contact sign follows because left odd sources anticommute with
the fields: their generating exponent is minus one half of the centered
field covariance. The covariance above is itself negative. Differentiating
this finite polynomial retains every mixed contact and every retained-scale
coefficient. Arbitrary original spectators are multiplied before this
kernel integration. Gauge-dependent `F_i` stay inside the gauge fiber.

## 4. Exact anomalous overlap axial law through every non-Gaussian image

Use left Grassmann derivatives. The generator is exactly the original
`chir(1-D)`, without spectral flattening or a projected field. The microscopic
matrix identities already proved in `measure_and_chiral.md` are

\[
\operatorname{Tr}[\mathrm{chir}(1-D)]=\operatorname{index}(D),
\]
\[
[\mathrm{chir}(1-D)]^TCD_m+CD_m\mathrm{chir}(1-D)
=2mC(1-D)\mathrm{chir}(1-D).
\]

Put `rho_m=prod_p W_beta(U_p) exp(lambda^T C D_m lambda/2)` only as the
existing full microscopic density, and keep an arbitrary original spectator
`O`. Since `partial_lambda rho_m=CD_m lambda rho_m`, the complete fine
density identity is

\[
\begin{aligned}
\partial_{\lambda_i}\{[\mathrm{chir}(1-D)\lambda]^i\rho_mO\}
={}&\bigl[\operatorname{index}(D)
 -m\lambda^TC(1-D)\mathrm{chir}(1-D)\lambda\bigr]\rho_mO\\
&-\rho_m[\mathrm{chir}(1-D)\lambda]^i\partial_{\lambda_i}O.
\end{aligned}
\]

The sign of the bilinear term comes from moving a left derivative across
the odd linear factor. The factor one half in skew symmetrization combines
with the displayed matrix identity's factor two. No assumption
`index(D) in 4Z` is used.

Let `rho_b[O]` denote exactly the full fine-fiber and Berezin integral in
Section 2 with `K_b` in place of `K`; this notation is only a label for that
specified integral. The transported axial current density is the full
integral of
`K_b b^{-1/2}Q_b chir(1-D)lambda rho_m O`. Differentiating the plus kernel
gives the actual contact identity

\[
c_bC^{-1}\partial_{\chi_b}K_b
=(\chi_b-b^{-1/2}Q_b\lambda)K_b.
\]

Hence that current density equals, componentwise,

\[
\begin{aligned}
&(\mathrm{chir}\,\chi_b)\rho_b[O]
 -c_b\mathrm{chir}\,C^{-1}\partial_{\chi_b}\rho_b[O]\\
&\quad-
\int_{\mathrm{fiber}}dU_{\rm free}\int d\lambda\,
 K_b\,b^{-1/2}Q_b\mathrm{chir}\,D\lambda\,\rho_mO.
\end{aligned}
\]

The last term is retained. In general `Q_b D` does not factor through
`Q_b`, and the current cannot be replaced by an asserted bare coarse overlap
generator. In particular, this formula keeps every induced interaction and
source coefficient in the actual non-Gaussian output.

For each fine coordinate,
`partial_lambda_i K_b=-(b^{-1/2}Q_b)_{ai} partial_chi_b_a K_b`.
Berezin integration by parts, with the even `K_b` to the left, yields

\[
\begin{aligned}
&\partial_{(\chi_b)_a}
 \int_{\mathrm{fiber}}dU_{\rm free}\int d\lambda\,
 K_b[b^{-1/2}Q_b\mathrm{chir}(1-D)\lambda]^a\rho_mO\\
&\quad=
\int_{\mathrm{fiber}}dU_{\rm free}\int d\lambda\,
 K_b\,\partial_{\lambda_i}
       \{[\mathrm{chir}(1-D)\lambda]^i\rho_mO\}.
\end{aligned}
\]

Insert the expanded fine identity above to obtain the exact blocked index
insertion, massive breaking and spectator variation. Integrating the last
coarse field makes its divergence integral zero and recovers the original
regulated Ward identity with all gauge-dependent rows. The phase convention
is recovered by multiplying the infinitesimal variation by `i alpha`.
Finite exponentiated changes of the complete fine variables likewise pass
through the integral with their original determinant Jacobian and transformed
kernel; neither a trivial Jacobian nor a local coarse order-four symmetry
is inferred.

For sources at intermediate retained scales, retain their kernel factors and
differentiate their explicitly ordered source polynomial in Section 3 before
the same integration by parts. Its displayed cross-scale covariance gives
all additional contact terms. This is an equality of finite exterior
polynomials and remains valid when the source-free final density vanishes.

## 5. Source relation, completed scope and remaining estimates

The November donor's full Fock coordinate calculus is explicit in
[`Fock/Rows.lean`, `put_row`, `take_row`, `Degree`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Rows.lean),
and its trace-minus-transposed-generator identity is
[`Fock/Semig.lean`, `dg_skew`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Semig.lean).
The source's actual non-Gaussian fiber assembly is retained as an explicit
obligation in
[`Ave/Home.lean`, `Effect.state`, `Effect.atFiber`, `Effect.assemblyV`, `vintage`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Ave/Home.lean).
These files were read at the pinned commit; their Git identities are recorded
in the check receipt. The SU(5) structures are not asserted to accept the
adjoint Majorana representation by substitution. Sections 1–4 construct and
prove the needed full-field finite counterparts directly for this measure.
No Lean elaboration is claimed.

C05 is supplied by the actual Haar disintegration, normalized kernel,
physical dilation and coefficientwise equality on the full coarse image.
C06 is supplied by the repeated normalized kernel, full cross-scale contacts,
and exact transported anomalous/massive/source Ward law. The field-dependent
charge insertion is kept inside the original gauge integral.

Not supplied: a bound for `(D_m+Q^dagger Q)^{-1}`, its local determinant,
physical reflected positivity, admission of an actual critical output into
a next-step analytic domain, an arbitrary-depth uniform normalized source
bound, the missing all-admitted index-mod-four statement, or a continuum/SUSY
construction. Those remain separate gates.
