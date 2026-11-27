# A positive original-current bound for the complete determinant defect

26 November 2026, Asia/Shanghai. Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
Original Wilson--Majorana B08; Issue149 / `cliff40-15`, continuing PR166.
Scientific input: `49e9dd7a2ae46c0b26485fc66c6e12b85be8a299`.
Inspected main: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.

**New actual-model result:** a positive bound for the signed combination
`c1 b2-c2 b1`, written entirely in the original complete `chi,S_0`
two-point source family. The additive mass contribution cancels exactly.
It applies after the full physical integration, including both independent
coarse integrations in each quadratic amplitude product and all four
independent copies when the squared inequality is expanded. It is not an established uniform
smallness bound. B08 remains open; accepted Wilson score remains 40.

## 1. Original quantities and separated domain

Keep the original `c_i,tau_i,s_i,b_i`, the original readouts `ell_1,ell_2`,
the full current `chi=chi^E+chi^B`, and the complete supercurrent `S_0`.
The pair notation `mathcal G^{Phi,Psi}(t)` is the original thermal
two-point spinor matrix with spatially summed sink `Phi_t` and point
probe `Psi(0)`, as in the companion
[complete Ward-defect source theorem](../strictness/full_ward_defect_adjoint.md).
Its order is sink followed by probe. Every four-spinor and color
coordinate, compact gauge link and original source term remains.

Use `beta=4/g^2>0`, `|m|<=1/2592`,
`kappa=1/[2(m+4)]` in the existing positive-transfer interval.
The safe separated domain is

\[
5\le t\le N-5.
\tag{1}
\]

For the determinant comparison use also `t<N/2`. Original B08 time
`t=N/3` satisfies both for `3|N`, `N>=15`.

The original exact scalar Ward relations and current identity are

\[
s_i+b_i+mc_i=0,\qquad
s_1=\partial_0^c c_2-2\tau_1,\qquad
s_2=\partial_0^c c_1-2\tau_2.
\tag{2}
\]

The published full-current theorem supplies the original coherent
adjoints of `chi` and `S_0`. Padding their two-step marks gives the
four-step current and centered-divergence marks

\[
T_\chi^{(4)}=T T_\chi^{(2)}T,\qquad
T_{\partial_0^c S_0}^{(4)}
=\frac12(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2).
\tag{3}
\]

Both obey the same coherent adjoint `-C gamma_0`. The second identity
follows by placing the original source at the two actual neighboring
slices. It needs no defect-source polynomial or equation of motion.

## 2. A positive matrix of complete physical sources

Use the positive thermal form of the companion theorem, conjugate
linear in its first entry:

\[
\langle\Phi,\Psi\rangle_t
=\frac1{N^3 Z_N}\sum_a
\operatorname{Tr}_{\mathrm{physical}}
\left[T^{N-t-4}
(T_{\Phi_a}^{(4)})^\dagger T^{t-4}T_{\Psi_a}^{(4)}\right].
\tag{4}
\]

Here `a` retains the full spinor index; `Z_N` and `T` have the exact
original canonical normalization. Equal entries in (4) are the squared
Hilbert--Schmidt norm of the complete operator-valued spinor, divided
by `N^3 Z_N`. The source kernels are bounded and the transfer powers
make the trace finite at (1).

The original readouts give, with their exact odd-order signs,

\[
\begin{gathered}
\langle\chi,\chi\rangle_t
=\langle\gamma_0\chi,\gamma_0\chi\rangle_t=c_2,
\qquad \langle\chi,\gamma_0\chi\rangle_t=c_1,\\
\langle\chi,\partial_0^cS_0\rangle_t=s_2,
\qquad \langle\gamma_0\chi,\partial_0^cS_0\rangle_t=s_1,\\
\langle\partial_0^cS_0,\partial_0^cS_0\rangle_t
=\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}).
\end{gathered}
\tag{5}
\]

The readout calculation uses
`-C^T(-C gamma_0)=gamma_0` and
`-(C gamma_0)^T(-C gamma_0)=I`. The middle source retains the entire
spinor under the original Clifford matrix; it does not select any
spinor coordinate. The original involution makes `c_i,s_i,b_i` real.

The Gram matrix of the three complete spinors in (5) is therefore

\[
\boxed{
\begin{pmatrix}
c_2&c_1&s_2\\
c_1&c_2&s_1\\
s_2&s_1&\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
\end{pmatrix}\ge0.}
\tag{6}
\]

In particular `c2>=0` and `c2^2-c1^2>=0`. Expanding its determinant,
without dividing by any current amplitude, gives

\[
\begin{aligned}
0\le{}&(c_2^2-c_1^2)
\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
-c_2(s_1^2+s_2^2)+2c_1s_1s_2.
\end{aligned}
\tag{7}
\]

Multiply by `c2` and collect the exact square. The result is

\[
\boxed{\begin{aligned}
|c_1s_2-c_2s_1|^2
\le (c_2^2-c_1^2)
\left[c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-s_2^2\right].
\end{aligned}}
\tag{8}
\]

The bracket is separately nonnegative by its two-source Gram minor.
If `c2=0`, positivity of (6) gives `c1=s1=s2=0`, so (8) still holds
with both sides zero. No current denominator has been assumed nonzero.

Equation (2) cancels the explicit mass:

\[
c_1b_2-c_2b_1
=-c_1s_2-mc_1c_2+c_2s_1+mc_2c_1
=-c_1s_2+c_2s_1.
\tag{9}
\]

Thus (8) is an actual bound for the original signed determinant defect,

\[
\boxed{\begin{aligned}
|c_1b_2-c_2b_1|^2
\le (c_2^2-c_1^2)
\left[c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-s_2^2\right].
\end{aligned}}
\tag{10}
\]

The core proof of (10) uses only the original mixed Ward relation (2)
and the original current marks. It does not need a substitution of an
unintegrated `B_0` polynomial by a lower-degree polynomial.

## 3. The right side uses only original two-current measurements

Expand both centered differences at their actual slices. Full temporal
translation invariance with the original antiperiodic continuation gives

\[
\begin{aligned}
\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(t)
={}&\frac14\Big[
\mathcal G^{S_0,S_0}(t)
-\mathcal G^{S_0,S_0}(t+2)\\
&\hspace{17mm}-\mathcal G^{S_0,S_0}(t-2)
+\mathcal G^{S_0,S_0}(t)\Big]\\
={}&-\frac14\Big[
\mathcal G^{S_0,S_0}(t+2)-2\mathcal G^{S_0,S_0}(t)
+\mathcal G^{S_0,S_0}(t-2)\Big].
\end{aligned}
\tag{11}
\]

For example the first term has sources at `t+1` and `1`, hence
separation `t`; the next two have separations `t+2` and `t-2`.
No source order is interchanged in these translations. At (1), even
the smallest separation `t-2` is at least three. All original clover
strips remain separated. The continuation at the probe slice `-1`
retains its original antiperiodic sign.

Substitution in (10) gives the full explicit current-only expression

\[
\boxed{\begin{aligned}
|c_1b_2-c_2b_1|^2
\le{}&(c_2^2-c_1^2)\Bigg\{
-\frac{c_2}{4}\ell_2\Big[
\mathcal G^{S_0,S_0}(t+2)-2\mathcal G^{S_0,S_0}(t)
+\mathcal G^{S_0,S_0}(t-2)\Big]-s_2^2\Bigg\}.
\end{aligned}}
\tag{12}
\]

The braces are nonnegative. `S_0` itself has the opposite coherent
adjoint sign, and its original selfcorrelator is nonpositive:

\[
\ell_2(\mathcal G^{S_0,S_0}(t))
=-\frac1{N^3Z_N}\sum_a
\left\|T^{(t-2)/2}T_{S_{0,a}}^{(2)}T^{(N-t-2)/2}
\right\|_{\mathrm{HS}}^2\le0.
\tag{12a}
\]

The negative second centered difference in (11) is the positive
divergence norm. Replacing that sign by a positive second difference
is incorrect.

Every source in (12) is already in the admitted full original
`chi,S_mu,T_0` current family. The calculation needs no new physical
six-fermion source estimate for this fully integrated expression.
This does not extend a conditional coarse-field estimate outside its
proved domain: the full coarse integration and signal comparison remain.

## 4. Complete defect selfcorrelation and scalar mass shifts

The companion's additional Ward theorem is proved by integration by
parts in an unfixed compact strip, with every temporal Haar link kept,
between physical gauge-invariant boundary wavefunctions. Only afterward
is the integral written using the positive transfer. It establishes,
on the complete physical Hilbert space,

\[
T_{B_0}^{(4)}=-T_{\partial_0^cS_0}^{(4)}-mT_\chi^{(4)}.
\tag{13}
\]

This is not a raw gauge-fixed kernel identity on arbitrary unphysical
boundary vectors. Nor is it an unintegrated field-polynomial identity
or a conditional coarse-field Ward identity.

The full `B_0,B_0` source includes its two-, four- and six-gluino terms.
Use (13) independently in its two disjoint physical source strips.
Both mixed terms are retained:

\[
\begin{aligned}
\ell_2(\mathcal G^{B_0,B_0})
&=\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
+2ms_2+m^2c_2,\\
|b_2|^2&=s_2^2+2mc_2s_2+m^2c_2^2.
\end{aligned}
\tag{14}
\]

Consequently

\[
\boxed{
c_2\ell_2(\mathcal G^{B_0,B_0})-|b_2|^2
=c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-|s_2|^2.
}
\tag{15}
\]

The same cancellation holds for any real scalar source shift. Use the
existing scalar counterterm-center notation `mu^0`, allowing it to depend
on the original parameters. Sesquilinearity gives exactly

\[
\begin{aligned}
&c_2\ell_2(\mathcal G^{B_0+\mu^0\chi,B_0+\mu^0\chi})
-|b_2+\mu^0c_2|^2\\
&=c_2\left[\ell_2(\mathcal G^{B_0,B_0})
+2\mu^0b_2+(\mu^0)^2c_2\right]
-\left[b_2^2+2\mu^0b_2c_2+(\mu^0)^2c_2^2\right]\\
&=c_2\ell_2(\mathcal G^{B_0,B_0})-b_2^2.
\end{aligned}
\tag{16}
\]

This is an identity for every scalar shift, not a choice obtained by
dividing by `c2` or optimizing a source direction. It removes only the
explicit source component parallel to `chi`. The original interacting
law, its mass and coupling dependence, and every field remain.

Because (16) holds as a function of the original parameters, its first,
second and mixed parameter derivatives agree identically whenever they
exist. All derivatives of `mu^0` cancel. This does not bound the remaining
derivatives of the interacting physical correlators.

## 5. A sufficient determinant estimate at the original signal scale

The original exact determinant identity is

\[
2(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1.
\tag{17}
\]

Therefore (10) proves the following actual comparison inequality:

\[
\boxed{\begin{aligned}
&\left|2(c_1\tau_2-c_2\tau_1)
-(c_1\partial_0^c c_1-c_2\partial_0^c c_2)\right|\\
&\quad\le
\sqrt{(c_2^2-c_1^2)
\left[c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-s_2^2\right]}.
\end{aligned}}
\tag{18}
\]

For example, if the positive expression under this square root is at
most one quarter of `(c1 partial c1-c2 partial c2)^2`, and the latter
unsquared expression is strictly positive, then

\[
\boxed{
\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{4}
\le c_1\tau_2-c_2\tau_1
\le\frac{3(c_1\partial_0^c c_1-c_2\partial_0^c c_2)}4.
}
\tag{19}
\]

The hypotheses just stated are not proved here. They are one sufficient
comparison, not a new acceptance criterion or a necessary lower-bound
gate. Positivity alone does not make the braces in (12) small.

The signal powers in (18) are exact bookkeeping: if the first positive
factor is bounded at power `N^-8` and the bracket at power `N^-10`,
their product has power `N^-18` and the square root has power `N^-9`,
the original determinant power. This statement assumes those bounds;
it does not assert an interacting scaling theorem.

All physical factors in (10) can be replaced by their original raw
amplitudes. Both sides then acquire the same fourth power of `Z_N`.
The degree-two determinant inequality (18) acquires the same second
power. The common partition cancels; no quantitative partition lower
bound is required for this comparison.

## 6. Response and remaining scope

The new positive expression needs only the original two-current source
family at the three displayed times. Its mass response differentiates
those physical correlators and the complete measure. It is not obtained
by differentiating (18) as an inequality. The first two Gaussian-map
derivative bounds from the earlier packet can be used only where the
actual source, generated interaction and complete integration have been
controlled on their stated domains.

The logarithmically growing third Gaussian derivative is not used in
this theorem. Neither this observation nor the scalar-shift cancellation
supplies the missing interacting first response. For fixed-output RC',
the actual output-coordinate derivative must also remain in the existing
direction along `beta_0=bar beta`. Original RC instead keeps its prescribed
bare coupling. No full C15 prerequisite is added to a sufficient direct
B08 proof.

Uniform strictness of the current Wronskian, a suitably small physical
positive expression in (12), the relative mass/coupling response,
endpoint signs and trajectory-domain bounds remain unproved. The new
result is the exact actual-model bound and its current-only, explicit-
mass-independent form after complete integration.

## Verification

`verify_physical_defect_gram.py` checks the complete Gram determinant
identity, both centered time differences, scalar-shift cancellation
through both real parameter derivatives, raw-partition homogeneity,
and the full spinor source/readout dictionary in a complete finite
thermal algebra fixture. That fixture is explicitly auxiliary and does
not replace the actual-model source or Ward proofs. The analytic proof
above supplies the full finite-regulator assertion. Source provenance
and exact file identities are recorded beside the verifier.
