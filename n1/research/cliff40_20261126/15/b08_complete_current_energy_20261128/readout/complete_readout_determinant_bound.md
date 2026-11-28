# Complete two-readout bound for the original electric remainder

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`. Original Wilson–Majorana
B08.3, Issue 149, task `cliff40-15`, PR 166. Input:
`a539cdbd386742764ec36ba1e963eb8bededdca7`.

This calculation sharpens the previous factor-two remainder bound by
retaining the relation between the two original spinor readouts. It uses
the full original current, all four spinor outputs, the physical trace,
and the two independent integrated amplitudes in each product. It makes
no change to the action, source, current or mass condition.

## 1. Original complete columns and their readouts

Use the original positive transfer `T`, two-step mark `T_(chi_a)`,
physical partition `Z_N`, original separation `t=N/3`, and original
readouts `c_1,c_2,tau_1,tau_2`. The output index `a` is the original free
spinor index. The admitted domain is `3|N`, `N>=36`, `beta>0`,
`|m|<=1/2592`. All Hilbert–Schmidt norms and inner products below are on
the complete physical space, summed over that full output index.

The three complete four-step columns to be used are

\[
\begin{gathered}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2},\\
T^{(t-4)/2}
\frac{T^2T_{\chi_a}-T_{\chi_a}T^2}{2}
T^{(N-t-4)/2},\\
T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}.
\end{gathered}
\tag{1}
\]

Here `T_(Phi_a)` is the existing notation for a complete four-step
error mark. For the previously calculated quadratic electric remainder
it is exactly its full `gamma_0` multiple followed by the original
centered difference, as in the pinned synthesis [3, equation (3)]. The
quantities `tau_(i,Phi)` are the same two original readouts of that
contribution; they do not define new renormalization observables.

The first column in (1) has squared norm `N^3 Z_N c_2(t)`. The complete
coherent adjoint `T_(chi_a)^dagger=(-C gamma_0)_(ab)T_(chi_b)` gives
the original two readouts by pairing the probe column with the source
column, inserting respectively `gamma_0` and the identity on the full
output spinor. In the original frame,

\[
-(-C\gamma_0)^T C=\gamma_0,\qquad
-(-C\gamma_0)^T C\gamma_0=I.
\tag{2}
\]

These are the signs obtained from the original ordered odd–odd trace,
whose overall minus sign remains. Thus the inner product of the first
column with its `gamma_0` multiple is exactly `N^3 Z_N c_1(t)`.
Pairing the first column with the second gives `N^3 Z_N partial_0^c c_2`;
inserting `gamma_0` gives `N^3 Z_N partial_0^c c_1`. Pairing with the
third gives `N^3 Z_N tau_(2,Phi)` and, with `gamma_0`,
`N^3 Z_N tau_(1,Phi)`.

The squared norm of the second column is exactly [3, equation (4)]

\[
\frac{N^3Z_N}{4}
\bigl[c_2(t-2)+c_2(t+2)-2c_2(t)\bigr].
\tag{3}
\]

All of these are identities for the original integrated model. They
remain true under the simultaneous kinetic polar unitary on every
transfer and marked source.

## 2. Keep both original readouts in one determinant

Apply the two-vector Gram determinant Cauchy inequality to the first
column and its `gamma_0` multiple, paired with the `gamma_0` multiple of
the second column and the third column. The mixed determinant is exactly

\[
(N^3Z_N)^2
\bigl[(\partial_0^cc_1)\tau_{1,\Phi}
      -(\partial_0^cc_2)\tau_{2,\Phi}\bigr].
\tag{4}
\]

The determinant of the first complete Gram matrix is

\[
(N^3Z_N)^2\,[c_2(t)^2-c_1(t)^2]>0.
\tag{5}
\]

The other Gram determinant is at most the product of its two full
squared norms, because its subtracted off-diagonal modulus squared is
nonnegative. Equations (3)–(5) prove

\[
\boxed{\begin{aligned}
&\frac{\left|(\partial_0^cc_1)\tau_{1,\Phi}
             -(\partial_0^cc_2)\tau_{2,\Phi}\right|}{c_2(t)^2}\\
&\quad\le
\sqrt{1-\frac{c_1(t)^2}{c_2(t)^2}}\,
\sqrt{\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}}\\
&\qquad\quad\times
\sqrt{\frac{\displaystyle\sum_a
\left\|T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}}.
\end{aligned}}
\tag{6}
\]

The Gram determinant inequality used here is an identity-level
Hilbert-space Cauchy inequality; it does not restrict the field space
or replace either source. In particular, there is no projection of the
spinor, gauge representation, Fock space, or physical source family.
Each product in (4) still contains two separately integrated amplitudes.

The original faithfulness theorem supplies `c_2>|c_1|`, so the first
factor in (6) lies in `(0,1]`. The previous separate triangle bounds
gave the coefficient `2` in its place. Equation (6) is a strict
improvement of that coefficient at every original point. It does not
assert a positive lower bound for (5) as the cutoff changes.

## 3. The matching determinant error

The same two-column relation gives the corresponding error in the
original Ward determinant. The complete linear combination of the
probe columns has squared norm

\[
(N^3Z_N)c_2(t)[c_2(t)^2-c_1(t)^2].
\tag{7}
\]

Ordinary Cauchy for that entire column therefore yields

\[
\boxed{
\frac{|c_1\tau_{2,\Phi}-c_2\tau_{1,\Phi}|}{c_2(t)^2}
\le
\sqrt{1-\frac{c_1(t)^2}{c_2(t)^2}}\,
\sqrt{\frac{\displaystyle\sum_a
\left\|T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}}.
}
\tag{8}
\]

Equations (6) and (8) use exactly the same full error source and the
same original current normalization. Neither inequality determines the
sign of the leading numerator or determinant. The required upper bound
on the actual full remainder norm, and the original leading integrated
comparison, are still separate obligations.

## Verification and scope

The companion exact program checks the original four-spinor readout
dictionary, both complete centered-time identities, and both Gram
inequalities in a full sixteen-state auxiliary Fock calculation with
noncommuting positive transfer and complete odd marks. It also checks
the coefficient-one Gram inequality algebraically. The finite Fock
example is only an algebra verification; it is not a Wilson field
configuration or an evaluation of any physical integral.

No actual endpoint sign, admissible tuned mass or original scaled
residual is supplied by this sharpening alone. It earns no completion
credit. Distinct analytic review is required and recorded separately.

## Exact imported sources

All paths are under `n1/research/cliff40_20261126/15/` at the input commit.

1. `b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md`,
   equations (7)–(10): original coherent adjoint and ordered trace.
2. `b08_actual_signal_20261128/source_norm/actual_source_relative_boundary.md`,
   equations (1)–(4): complete physical source norm and four-step padding.
3. `b08_physical_sign_search_20261128/ward_mass/concurrent_actual_source_synthesis.md`,
   equations (3)–(5): exact complete electric remainder and centered norm.
4. `b08_local_current_control_20261128/normalization/inputs/full_physical_chi_faithfulness.md`,
   statement (2): strict original `c_2>|c_1|`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
