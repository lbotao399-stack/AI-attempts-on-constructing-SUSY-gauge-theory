# Exact absorption of the scalar electric-current term

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-15`, Issue 149, PR 166; original Wilson–Majorana B08.3.
Input: `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`.

The complete centered electric remainder contains a scalar multiple of
the complete original electric mark. That term need not be estimated
relative to the full current: it can be absorbed exactly, with a strictly
positive coefficient. Both original mixing readouts acquire the same
factor, which cancels from the original Ward mass, its derivatives and
its zero condition. The differentiated source and centered-score terms
remain in their exact orders and still require a physical estimate.

## 1. Original complete equation

Use the existing potential-centered presentation and original hopping
normalization,

\[
T=(2\kappa)^{-6N^3}M_gKM_g,\qquad
M_g=(vF_\kappa)^{1/2},\qquad
\kappa=\frac1{2(m+4)},\qquad
\widehat\lambda_\kappa^j(x)
=F_\kappa^{-1/2}F_\kappa[\lambda^j(x)]F_\kappa^{-1/2}.
\tag{1}
\]

Every canonical mode, creation and annihilation order, gauge link and
four-spinor output is retained. The source spinor index is implicit
only where the inherited matrix product already preserves it; the
complete equality holds for each free output index `a`.
The link products in (3) act on the full kinematic gauge/Fock space
until their complete original color contraction is taken. Their charged
intermediate states are retained; the transfer inside those factors
cannot be replaced by its restriction to physical states. The complete
contracted source is then inserted in the original physical trace.
For each original site and spatial direction, `e=(x,i)` and
`b=(x-e_i,i)` are the distinct outgoing and incoming bonds.
The one-bond derivative `partial_beta^(e) K` differentiates only the
specified kinetic factor, with all other factors and the source fixed.
The original constant-representation kinetic eigenvalue is

\[
\lambda_0(\beta)=\frac{2e^{-\beta}I_1(\beta)}{\beta}.
\tag{2}
\]

The complete product rule [1, equation (26)] and its exact centering
[2, equation (20)] give the following equality after moving the
one scalar self-term to the left:

The absorption of `-T_(chi^E)/beta` was already performed in [1,
equation (26)]. The additional step here absorbs the centered-score
multiple as well, evaluates the combined factor exactly, and proves
its cancellation from the original Ward quotient and responses.

\[
\begin{aligned}
&\left(1+\frac1\beta+\partial_\beta\log\lambda_0\right)T_{\chi^E}
\\
={}&\frac12\sum_{x,i,j}\gamma_0\gamma_i
\operatorname{tr}_2\Bigl[T_j\bigl(
[U_e,T\widehat\lambda_\kappa^j(x)T]U_e^{-1}
-[U_b^{-1},T\widehat\lambda_\kappa^j(x)T]U_b
\bigr)\Bigr]
\\
&+\frac{(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j}\gamma_0\gamma_i
[L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]]KM_g
\\
&-\frac{(2\kappa)^{-12N^3}}\beta M_g
\sum_{x,i,j}\gamma_0\gamma_i\Bigl[
\left(\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\right)
vF_\kappa[\lambda^j(x)]L_e^jK
\\
&\hspace{27mm}
+L_e^jK vF_\kappa[\lambda^j(x)]
\left(\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\right)
\\
&\hspace{27mm}
+\left(\partial_\beta^{(b)}K-(\partial_\beta\log\lambda_0)K\right)
vF_\kappa[\lambda^j(x)]R_b^jK
\\
&\hspace{27mm}
+R_b^jK vF_\kappa[\lambda^j(x)]
\left(\partial_\beta^{(b)}K-(\partial_\beta\log\lambda_0)K\right)
\Bigr]M_g
\\
&+\frac{2(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j,k,\ell}\gamma_0\gamma_i\epsilon_{k\ell j}
\Bigl(
[L_e^k,vF_\kappa[\lambda^j(x)]]L_e^\ell
-[R_b^k,vF_\kappa[\lambda^j(x)]]R_b^\ell
\Bigr)KM_g.
\end{aligned}
\tag{3}
\]

No term of the inherited complete equation is omitted. In particular,
the final three displayed structures include the full differentiated
spatial density, fermion connection, coherent source and induced cubic
coefficients. The leading link commutator retains both bond orientations.

The four scalar pieces removed from the centered kinetic derivatives
sum to `-(partial_beta log lambda_0) T_(chi^E)` exactly. Their order is
the full original anticommutator, since each Haar derivative commutes
with its kinetic convolution. The other scalar self-term is exactly
`-T_(chi^E)/beta`, from the original color/Lie-bracket reduction [3].
Thus their combined sign on the left of (3) is positive.

## 2. The factor is positive and explicitly bounded

The inherited modified Bessel functions have the complete positive
series

\[
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{n+2k}}{k!(n+k)!},\qquad \beta>0.
\tag{4}
\]

Differentiating this series gives
`partial_beta I_1=I_2+I_1/beta`. Therefore

\[
\boxed{
1+\frac1\beta+\partial_\beta\log\lambda_0
=\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta>0.
}
\tag{5}
\]

This positivity holds at every positive coupling parameter. The
complete positive-integral and recurrence estimates in [2, equations
(14)–(19)] also give

\[
1-\frac2\beta\le\frac{I_2(\beta)}{I_1(\beta)}<1.
\tag{6}
\]

Hence, on the inherited `beta>=4` domain,

\[
\boxed{
\frac34\le1-\frac1\beta
\le\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta
<1+\frac1\beta\le\frac54,
}
\tag{7}
\]

\[
\frac45<
\left(\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta\right)^{-1}
\le\frac43,
\qquad
\left|
\left(\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta\right)^{-1}-1
\right|\le\frac4{3\beta}.
\tag{8}
\]

The last inequality uses `|I_2/I_1+1/beta-1|<=1/beta` and the
lower bound `3/4`. It is not a bound on the original electric/current
source ratio; no such ratio is needed to divide (3) by (5).

## 3. The original mass and admissibility are unchanged

The original mixing current is `T_0=gamma_0 chi^E`. Multiply (3) by
the original `gamma_0`, insert the original centered temporal difference
and take either complete spinor readout with the unchanged complete
probe. Linearity, with beta held constant in the temporal difference,
shows that the readouts of its full right-hand side are precisely

\[
\left(\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta\right)\tau_1,
\qquad
\left(\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta\right)\tau_2.
\tag{9}
\]

The full physical trace, both thermal arcs, all four output rows and
the independent integrated amplitudes are the original ones. Equation
(9) is an exact reevaluation of (3), not a replacement physical source
or a discarded component of the original current.

Keeping the actual original `s_1,s_2,c_1,c_2` fixed, ordinary algebra
then gives

\[
\boxed{\begin{aligned}
&\frac{
s_2\left(\frac{I_2}{I_1}+\frac1\beta\right)\tau_1
-s_1\left(\frac{I_2}{I_1}+\frac1\beta\right)\tau_2}
{c_1\left(\frac{I_2}{I_1}+\frac1\beta\right)\tau_2
-c_2\left(\frac{I_2}{I_1}+\frac1\beta\right)\tau_1}
\\
&\qquad=
\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}
=\mathfrak m.
\end{aligned}}
\tag{10}
\]

Both numerator and denominator acquire the same strictly positive
factor. Their signs, nonvanishing, common zeros and vanishing orders
are preserved. In particular the original condition `delta_N(m)!=0`
is exactly equivalent to nonvanishing of the denominator on the first
line of (10). The physical original mass and its scaled limit are
unchanged.

The original mixing coefficient `A` must still be tracked correctly:

\[
\frac{s_1c_2-s_2c_1}
{\left(\frac{I_2}{I_1}+\frac1\beta\right)
 (c_1\tau_2-c_2\tau_1)}
=\left(\frac{I_2}{I_1}+\frac1\beta\right)^{-1}A.
\tag{11}
\]

Thus an auxiliary evaluation using the full right-hand side of (3)
must multiply its mixing readout by (5) to recover the original `A`.
There is no claim that the mixing coefficient itself is invariant
under that algebraic rescaling.

## 4. Parameter derivatives and the exact remainder that remains

Equation (10) is an identity of functions wherever the original
denominator is nonzero. It therefore preserves every existing mass,
coupling and mixed derivative on their domains, including derivatives
along an admitted prescribed-output-coupling curve. In a direct
quotient differentiation the derivative of the scalar factor cancels
between numerator and denominator. It must be retained until that
cancellation is performed. In particular,

\[
\partial_m
\frac{\left(\frac{I_2}{I_1}+\frac1\beta\right)
      (s_2\tau_1-s_1\tau_2)}
     {\left(\frac{I_2}{I_1}+\frac1\beta\right)
      (c_1\tau_2-c_2\tau_1)}
=\partial_m\mathfrak m,
\tag{12}
\]

with the same equality for `partial_beta` and for the total derivative
on the original output-coupling constraint. No new coupling path is
chosen by this identity.

For subsequent remainder estimates, the complete four-step error mark
is constructed from the **last three structures on the right of (3)**:
apply the inherited `gamma_0` and the exact centered mark
`(T^2 (whole two-step mark) - (whole two-step mark) T^2)/2`.
All those displayed terms are retained. The former scalar multiple
of `T_(chi^E)` is already paid exactly by (5) and is not included a
second time as an error. The complete-current Cauchy and Gram estimates
from [4] can then be applied to this remaining whole marked column.

This removes one previously listed physical-norm obligation: a bound
for the scalar self-term does not require a separate electric/full-current
comparison. It does **not** remove that issue for weighted electric
sources, complete density derivatives or the other ordered terms in
(3), nor prove that their combined current-relative norm is small.
The leading integrated endpoint shape and the temporal-difference
estimate also remain. Consequently no physical sign, tuned mass,
scaled Ward-mass limit or additional completion credit is inferred.

## Exact source and verification record

All source paths below are at the input commit under
`n1/research/cliff40_20261126/15/`.

1. `b08_complete_current_energy_20261128/current/sources/concurrent_complete_temporal_clover_commutator.md`,
   equations (12), (13), (26): complete ordered link product rule.
2. `b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md`,
   equations (14)–(21): original score, exact centering and surviving terms.
3. `b08_physical_sign_search_20261128/ward_mass/complete_color_traced_remainder.md`,
   equations (2)–(10): both Haar signs and complete color reduction.
4. `b08_complete_current_energy_20261128/readout/complete_readout_determinant_bound.md`,
   equations (1)–(8): complete four-step norms and both readout inequalities.
5. `b08_running_mass_20261128/inputs/condition_updated.md`,
   equations (2.1)–(3.3): original mass, mixing and parameter conventions.

The companion checker verifies exact common-factor cancellation,
unchanged mixing conversion, complete noncommutative centering, and
rigorous Bessel intervals. It does not evaluate a physical gauge
integral or prove the still missing relative remainder estimate.
The inherited color/Lie-algebra calculation is cited, not counted as
a new execution of every part of that calculation.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
