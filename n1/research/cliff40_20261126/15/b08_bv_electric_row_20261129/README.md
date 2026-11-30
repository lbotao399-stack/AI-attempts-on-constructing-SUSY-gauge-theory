# The actual electric derivative row

29 November 2026, America/New_York. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro, with separately attributed
authors and distinct internal AI reviews.

**The complete integrated electric row has an explicit negative lower
bound, valid for either sign of its electric–magnetic cross. The
required positive margin on the possible numerator-zero set remains
open.** No actual same-mass numerator bracket, determinant margin or
original admissible small-ratio sequence is certified. Reviewed score
remains `1011/25 = 40.44`; target 40.45 is not established.

Exact input: [PR #236](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/236),
commit `f029481e684c69c9d0a0d69da4dccae9fedb08a9`, tree
`b67e0620e3d8ee4b0f5e31a34314987b7a4732df`.
Explicit stack base: `work/149-bv-momentum-gram-20261129`.
The [work packet](WORK_PACKET.md) records task `cliff40-15`, original
Wilson–Majorana B08.3, [Issue 149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149).

## 1. The original feasible-set target

Use the complete derivative Gram entries specified for this task:

\[
A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t,\qquad
C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t,
\qquad G_{\mathrm{plus}}=-\partial_0^cc_2(t)>0.
\]

Here the centered difference is
\(\partial_0^cf(t)=[f(t+1)-f(t-1)]/2\), with the original physical
pairing and every spinor output. The inherited positive Wronskian is
\(W=c_1\partial_0^cc_1-c_2\partial_0^cc_2\). The exact relation is

\[
P=0\quad\Longrightarrow\quad
\frac{\delta}{W}=\frac{A+C}{G_{\mathrm{plus}}}
=\frac{(A+C)/c_2(t)}{G_{\mathrm{plus}}/c_2(t)}.
\]

This continuation tests the row \(A+C\). A positive \(C\) is not
an added requirement. Strict positivity of the complete source Gram
does not sign this row.

The physical family remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\]

Every original source coefficient and singular-chart Pfaffian
polynomial, electric and magnetic term, even/odd sign, Wilson and
source/cubic contact remains. Both thermal arcs and all equal-momentum
state sectors remain in each history. Products retain two independent
histories and their independent momentum sums. The actual normalization
is always \(N^3Z_Nc_2(t)\).

## 2. A complete integrated bound, with the actual divisor retained

The [electric-row proof](electric/complete_integrated_electric_row_bound.md)
first contracts the entire spatial magnetic sum in the full canonical
source map. The original hat denotes this normalized map. Its exact
four-spinor square is

\[
\begin{aligned}
\sum_a\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
             \widehat{\sum_x\chi_a^B(x)}
&=2\sum_{i<j,x,y,c,d}
 F_{ij}^{\,c}(x)(B_m^{-1})_{xc,yd}F_{ij}^{\,d}(y)I\\
&\preceq\frac{24N^3}{1+m}I.
\end{aligned}
\]

All spatial and color cross terms remain. The constant uses all four
clover leaves and the original bound \(B_m\succeq(1+m)I\).

For a pair of actual transfer eigenvalues \(r>s>0\), the full
magnetic middle mark has the exact paired derivative weight

\[
\frac12(rs)^{t-1}(r^2-s^2)(r^t-s^t)
=\frac12r^N(s/r)^{t-1}[1-(s/r)^2][1-(s/r)^t].
\]

Bounding this complete positive weight and summing the full physical
trace gives

\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{24}{(1+m)(t+1)}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\]

The proof also gives a finite commutator sum for the actual derivative
Gram, with every original transfer power and complete source mark
retained. Its mixed entry is \(A+C\); its positive diagonal entries
are not used to assign a sign to that mixed entry.

Completing the square within the full derivative form gives

\[
\begin{aligned}
A+C={}&-\partial_0^c
\left\langle\chi^E+\tfrac12\chi^B,
             \chi^E+\tfrac12\chi^B\right\rangle_t
-\tfrac14[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]\\
>{}&-\frac6{(1+m)(t+1)}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\end{aligned}
\]

The combination inside this algebraic square does not replace the
original current or probe. At the same actual current signal,

\[
\boxed{
\frac{A+C}{c_2(t)}>
-\frac{46656}{2591(N+3)c_2(t)}
\left(\frac{N-3}{N+3}\right)^{(N-3)/6}.}
\]

This is an integrated bound on the negative part. The actual
\(c_2(t)\) is still present, and the bound remains negative. It
does not give a positive determinant margin on \(P=0\).

## 3. Full local contacts and their exact thermal cancellation

The [contact and sewing proof](thermal/complete_electric_magnetic_contact.md)
starts with the entire electric middle anticommutator, including the
derivatives of the complete canonical density and all source contacts.
In its symmetrized product with the complete magnetic middle mark,
the coefficient of a derivative on the subsequent gauge wavefunction
cancels exactly by the full canonical anticommutators and spinor
contraction.

Its remaining quadratic operator is equation (9) of that proof: the
electric-row adjoint multiplies the derivative of the **complete
left-divided magnetic source**, with its full density congruence, and
the adjoint of that whole ordered product is added. The original
inverse-spatial-matrix and pairing derivatives both remain. The exact
uniform norm bound is

\[
\left\|\text{the complete symmetrized middle contact}\right\|
<\frac{27000N^3}{\beta_N}.
\]

The entire spatial contact is nonzero. At the original flat gauge
field its full curvature derivative produces a nonzero fermion-pair
creation polynomial and its adjoint. The proof retains the complete
Fourier sum; the coefficient at an allowed momentum only witnesses
nonidentity. This calculation does not evaluate a physical Haar center.

In the actual mixed thermal trace, moving the interior \(T^t\)
to the right leaves two complete transfer commutators. The local
contact contributes exactly

\[
\frac1{2N^3Z_N}\operatorname{Tr}_{\mathrm{physical}}
\left[T^N\,\text{the complete symmetrized middle contact}\right].
\]

This contribution is independent of \(t\); its centered difference
is zero. Both remaining source commutators are displayed in equation
(23) of the proof. A bound or sign for the local contact therefore
does not supply the desired sign of the actual derivative cross.

## 4. The longitudinal defect and all scalar-insertion contacts

The [signed diagnostic](signed/complete_longitudinal_mass_contact.md)
retains the exact same-mass identities

\[
\frac{2P}{Z_N^2}
=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,
\qquad
2\delta=W+c_1b_2-c_2b_1.
\]

The complete uniform scalar insertion is
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\).
Its original odd variation has a source contact. With a superscript
\(\Sigma\) denoting the full inserted amplitude, the exact
unnormalized identity is

\[
\widehat s_i^\Sigma+\widehat b_i^\Sigma
+m\widehat c_i^\Sigma=\widehat c_i.
\]

When differentiating the full longitudinal expression, this contact
cancels the apparent positive Wronskian term. The result is

\[
\begin{aligned}
\partial_mP=-\big[&
(\partial_0^c\widehat c_1^\Sigma)\widehat\tau_1
+(\partial_0^c\widehat c_1)\widehat\tau_1^\Sigma\\
&-(\partial_0^c\widehat c_2^\Sigma)\widehat\tau_2
-(\partial_0^c\widehat c_2)\widehat\tau_2^\Sigma\big].
\end{aligned}
\]

Both histories and every scalar/source/cubic contact remain. The
inherited source-free mass order and positive highest polynomial
coefficients do not sign these complete mixed insertions on the cap.
This is explicitly a diagnostic replay of inherited contacts, with
zero new primary-science credit.

No actual numerator endpoint sign is produced. No original admissible
sequence with nonzero determinant and
\(N|P/\widehat\delta|\longrightarrow0\) is produced. Other original
mass brackets and the original small-ratio alternative remain allowed;
no additional mass-gap, uniqueness, slope or fixed-endpoint condition
is imposed.

## 5. Distinct review, exact reproduction and unchanged acceptance

There are two primary exact method groups and one inherited diagnostic
group. The three distinct internal AI reviews are:

- [Complete contact and thermal sewing](reviews/root_thermal_review.md):
  `/root` reviews `/root/staple_tensor_extension`.
- [Integrated electric-row bound](reviews/staple_electric_review.md):
  `/root/staple_tensor_extension` reviews `/root/current_margin_audit`.
- [Full longitudinal mass contacts](reviews/current_margin_signed_review.md):
  `/root/current_margin_audit` reviews `/root/signed_acceptance`.

The [acceptance review](acceptance/acceptance_review.md) retains the
original criterion and zero new completion credit. All exact input
bytes, calculations, scripts, receipts and reviews are manifest bound.
From the repository root, reproduce with

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/verify_packet.py --replay
```

The finite checks verify the stated algebra and complete clover
geometry. They do not evaluate the interacting thermal Haar integral.
The analytic estimates have the scopes stated above; no external
human refereeing or formal proof verification is claimed. Every
previous scientific packet, the direct Ward lane, ledger and original
acceptance clauses remain unchanged.
