# Full longitudinal Ward-mass Gram and its complete first response

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/longitudinal_mass`. 27 November 2026, America/Los_Angeles.
Original Wilson–Majorana route, Issue 149, task `cliff40-15`, B08.3.
Immutable input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

This is an actual finite-regulator inequality and a sufficient tuning
target. It does not prove the required small Gram bounds or an actual
tuned sequence. No score or acceptance condition is changed.

## 1. Original law, complete source columns and reality

Work at theta zero in the original unfluxed background, with periodic
compact SU(2) links, the single complete adjoint Majorana field, and
the original antiperiodic temporal spin structure. Retain every clover
leaf, all four output spinor positions, every source contact, and all
independent compact integrations. Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta>0,\qquad |m|\le1/2592.
\tag{1}
\]

Use the original readouts and mass from [the original condition][condition]:

\[
\begin{gathered}
\delta=c_1\tau_2-c_2\tau_1,\qquad
s_i+b_i+mc_i=0,\\
\mathfrak m=m+\widehat\mu,\qquad
\widehat\mu=\frac{b_1\tau_2-b_2\tau_1}{\delta}
\quad\text{when }\delta\ne0.
\end{gathered}
\tag{2}
\]

The bracket is precisely the complete normalized column already
constructed in [the physical first-response theorem][response], not
a new field:

\[
[\Phi]_{t,\chi}
=\frac{(T^{[t-4]})^\dagger T_\Phi^{(4)}T^{[N-t-4]}}
{\sqrt{N^3Z_Nc_2}}.
\tag{3}
\]

The integer transfer factors, complete four-step source kernels and
their differentiability are those of that theorem. All physical
states and kinetic characters remain in (3). Its normalization is
the squared norm of the complete chi column; no partition lower
bound is inserted. The accepted [strict physical-current theorem][strict]
supplies \(c_2>0\) on (1).

All pairings below use its underlying real Hilbert space:

\[
\langle[\Phi],[\Psi]\rangle
=\operatorname{Re}\sum_\alpha\operatorname{Tr}_{\rm physical}
([\Phi]_\alpha^\dagger[\Psi]_\alpha).
\tag{4}
\]

The existing label \(\alpha\) here denotes the free spinor output of the
entire column. All four outputs are summed in (4); the original
color labels remain inside each complete source. Both real and
imaginary coordinates of every operator entry are retained. The
norm and tensor products below are over this real Hilbert space.
The two tensor factors are two independent complete physical
histories. No Hilbert-space or source projection is used.

Suppress only the already displayed subscript \(t,\chi\). The
complete coherent adjoint and odd source order give

\[
\begin{aligned}
\|[\chi]\|^2&=1,&
\langle[\chi],\gamma_0[\chi]\rangle&=c_1/c_2,\\
\langle[\chi],[\partial_0^cT_0]\rangle&=\tau_2/c_2,&
\langle\gamma_0[\chi],[\partial_0^cT_0]\rangle&=\tau_1/c_2,\\
\langle[\chi],[B_0]\rangle&=b_2/c_2,&
\langle\gamma_0[\chi],[B_0]\rangle&=b_1/c_2.
\end{aligned}
\tag{5}
\]

These real readouts are imported with their original signs. For the
cross source needed below, real polarization of the complete source
map gives

\[
\langle[\partial_0^cT_0],[B_0]\rangle
=\frac{\operatorname{Re}\ell_2(
\mathcal G^{\partial_0^cT_0,B_0})}{c_2}.
\tag{6}
\]

Keeping the real part in (6) avoids assuming an extra reality
identity for an unpolarized cross source. The positive self-pairings
are \(\|[\Phi]\|^2=\ell_2(\mathcal G^{\Phi,\Phi})/c_2\).
The complete \(B_0\) source has its cubic term, so its self-pairing
retains up to six original gluino insertions before the exact Ward
identification. It is not a product of separately mapped source
operators.

## 2. The longitudinal two-history identity

Expand the complete tensor pairing using (5):

\[
\begin{aligned}
&\frac12\Big\langle
[\chi]\otimes\gamma_0[\chi]
-\gamma_0[\chi]\otimes[\chi],\\
&\hspace{55pt}
[\partial_0^cT_0]\otimes[B_0]
-[B_0]\otimes[\partial_0^cT_0]\Big\rangle\\
&=\langle[\chi],[\partial_0^cT_0]\rangle
  \langle\gamma_0[\chi],[B_0]\rangle
 -\langle[\chi],[B_0]\rangle
  \langle\gamma_0[\chi],[\partial_0^cT_0]\rangle\\
&=\frac{b_1\tau_2-b_2\tau_1}{c_2^2}.
\end{aligned}
\tag{7}
\]

Every original product of integrated amplitudes remains a product
of independent complete histories. In particular (7) does not
identify the two gauge integrations.

For any two complete columns, direct expansion gives

\[
\frac12\|[\Phi]\otimes[\Psi]-[\Psi]\otimes[\Phi]\|^2
=\|[\Phi]\|^2\|[\Psi]\|^2
 -\langle[\Phi],[\Psi]\rangle^2\ge0.
\tag{8}
\]

Apply Cauchy–Schwarz to (7) only after that exact expansion.
Since \(\gamma_0\) is a self-adjoint involution on all four
spinor outputs, the first factor has half squared norm
\(1-c_1^2/c_2^2\). Equations (6)–(8) therefore prove

\[
\boxed{\begin{aligned}
|b_1\tau_2-b_2\tau_1|
\le{}&\sqrt{c_2^2-c_1^2}\,
\Big[
\ell_2(\mathcal G^{\partial_0^cT_0,\partial_0^cT_0})
\ell_2(\mathcal G^{B_0,B_0})\\
&\hspace{45pt}
-\{\operatorname{Re}\ell_2(
\mathcal G^{\partial_0^cT_0,B_0})\}^2
\Big]^{1/2}.
\end{aligned}}
\tag{9}
\]

Thus the original mass shift satisfies the same right side divided
by \(|\delta|\), wherever the original determinant is nonzero.
This is an actual full-source bound; no finite auxiliary model is
used as a physical premise.

The two different affine directions can now be checked exactly.
Adding a real scalar multiple of \([\partial_0^cT_0]\) to
\([B_0]\) leaves its entire antisymmetrized tensor in (7)
unchanged. Adding \(\mu[\chi]\), with a real scalar \(\mu\),
changes the scalar in (7) by

\[
\mu\frac{c_1\tau_2-c_2\tau_1}{c_2^2}.
\tag{10}
\]

Consequently the quotient changes by exactly \(\mu\). The new
Gram retains the longitudinal additive mass information that is
absent from the earlier chi/defect Gram. These algebraic checks
do not replace any original physical source.

## 3. Complete first-mark Gram, including all six terms

Let \(\partial\) be either \(\partial_m\), \(\partial_\beta\),
or the full derivative along an independently specified real
differentiable parameter curve. As in [the source theorem][response],
it differentiates both complete outer transfer factors, the entire
marked source kernel and the denominator in (3).

For any two of these complete differentiable columns, differentiating
their antisymmetrized tensor and retaining both cross terms gives

\[
\boxed{\begin{aligned}
&\frac12\left\|\partial\big(
[\Phi]\otimes[\Psi]-[\Psi]\otimes[\Phi]\big)\right\|^2\\
={}&\|\partial[\Phi]\|^2\|[\Psi]\|^2
  +\|[\Phi]\|^2\|\partial[\Psi]\|^2\\
&+2\langle\partial[\Phi],[\Phi]\rangle
     \langle[\Psi],\partial[\Psi]\rangle\\
&-\langle\partial[\Phi],[\Psi]\rangle^2
 -\langle[\Phi],\partial[\Psi]\rangle^2\\
&-2\langle\partial[\Phi],\partial[\Psi]\rangle
      \langle[\Phi],[\Psi]\rangle\ge0.
\end{aligned}}
\tag{11}
\]

The third term is required when the first column is the electric
response. It vanished in the previously normalized-chi formula
because \(\langle\partial[\chi],[\chi]\rangle=0\).
That simplification is not valid for
\([\Phi]=[\partial_0^cT_0]\).

Differentiate the exact scalar pairing (7), then apply
Cauchy–Schwarz to its two derivative terms. The result is

\[
\boxed{\begin{aligned}
&\left|\partial\frac{b_1\tau_2-b_2\tau_1}{c_2^2}\right|\\
\le{}&\sqrt{1-c_1^2/c_2^2}\,
\left[\frac12\left\|\partial\big(
[\partial_0^cT_0]\otimes[B_0]
-[B_0]\otimes[\partial_0^cT_0]\big)\right\|^2\right]^{1/2}\\
&+\left[\frac12\|
[\partial_0^cT_0]\otimes[B_0]
-[B_0]\otimes[\partial_0^cT_0]\|^2\right]^{1/2}\\
&\hspace{15pt}\times
\left[\frac12\left\|\partial\big(
[\chi]\otimes\gamma_0[\chi]
-\gamma_0[\chi]\otimes[\chi]\big)\right\|^2\right]^{1/2}.
\end{aligned}}
\tag{12}
\]

Both differentiated squared norms are the complete Gram (11),
with the displayed full sources. In the last one it is equivalently
the retained original expression

\[
2\|\partial[\chi]\|^2
-2\langle\partial[\chi],\gamma_0[\chi]\rangle^2
-2\frac{c_1}{c_2}
 \langle\partial[\chi],\gamma_0\partial[\chi]\rangle.
\tag{13}
\]

The existing determinant identity supplies the other quotient factor:

\[
\frac{\delta}{c_2^2}
=-\frac12\left\langle
[\chi]\otimes\gamma_0[\chi]-\gamma_0[\chi]\otimes[\chi],
[\chi]\otimes[\partial_0^cT_0]
-[\partial_0^cT_0]\otimes[\chi]\right\rangle.
\tag{14}
\]

Taking the derivative of the ratio of (7) to (14) gives exactly

\[
\partial\widehat\mu
=\frac{c_2^2}{\delta}\left[
\partial\frac{b_1\tau_2-b_2\tau_1}{c_2^2}
-\widehat\mu\,\partial\frac{\delta}{c_2^2}\right].
\tag{15}
\]

Consequently a fully explicit positive bound for
\(|\partial\widehat\mu|\) is

\[
\boxed{\begin{aligned}
\frac{c_2^2}{|\delta|}\Bigg\{&
\sqrt{1-c_1^2/c_2^2}\Bigg[
\left(\frac12\left\|\partial\big(
[\partial_0^cT_0]\otimes[B_0]
-[B_0]\otimes[\partial_0^cT_0]\big)\right\|^2\right)^{1/2}\\
&\hspace{15pt}
+|\widehat\mu|\left(\frac12\left\|\partial\big(
[\chi]\otimes[\partial_0^cT_0]
-[\partial_0^cT_0]\otimes[\chi]\big)\right\|^2\right)^{1/2}\Bigg]\\
&+\Bigg[
\left(\frac12\|
[\partial_0^cT_0]\otimes[B_0]
-[B_0]\otimes[\partial_0^cT_0]\|^2\right)^{1/2}\\
&\hspace{15pt}
+|\widehat\mu|\left(\frac12\|
[\chi]\otimes[\partial_0^cT_0]
-[\partial_0^cT_0]\otimes[\chi]\|^2\right)^{1/2}\Bigg]\\
&\hspace{15pt}\times
\left(\frac12\left\|\partial\big(
[\chi]\otimes\gamma_0[\chi]
-\gamma_0[\chi]\otimes[\chi]\big)\right\|^2\right)^{1/2}
\Bigg\}.
\end{aligned}}
\tag{16}
\]

Each first-mark quantity in (16) is expanded by (11), with all
six terms retained. Formula (16) follows from differentiating an
identity, not by differentiating the value bound (9).
For the actual Ward mass,

\[
\partial_m\mathfrak m=1+\partial_m\widehat\mu,
\qquad
\partial_\beta\mathfrak m=\partial_\beta\widehat\mu.
\tag{17}
\]

On a prescribed coupled curve the extra bare-mass derivative is
retained by the ordinary full chain rule. No coupling trajectory
is constructed here.

## 4. The cubic source and the normalization derivatives remain

The source in every displayed Gram is the entire original polynomial
from [the finite Ward theorem][ward]:

\[
\begin{aligned}
B_0(x)={}&-R(x)+\sum_a\gamma(F^a)(W\lambda)^a(x)\\
&+\frac1\beta\sum_{\mu,a}\gamma_\mu\lambda_x^a
\Big[\lambda^TC\big(
X_{(x,\mu),a}D_W
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\big)\lambda\Big].
\end{aligned}
\tag{18}
\]

Here \(R\) is the unchanged full sum of product, Bianchi and
force defects, and \(W\) is the unchanged Wilson operator in that
source. Equation (18) uses only \(g^2/4=1/\beta\). The two link
derivatives keep their original adjoint transport, spin matrices,
and temporal seam signs. All original source contacts are inserted
before the complete strip integration.

The bare polynomial has no explicit mass derivative. Its explicit
coupling derivative is exactly

\[
-\frac1{\beta^2}\sum_{\mu,a}\gamma_\mu\lambda_x^a
\Big[\lambda^TC\big(
X_{(x,\mu),a}D_W
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\big)\lambda\Big].
\tag{19}
\]

This is only the explicit polynomial derivative. The full derivative
in (11)–(16) also differentiates the complete source map, fermion
density, all transfer factors and the common current normalization.
The imported construction proves existence of all those derivatives
on compact parameter rectangles inside \(m>-1,\beta>0\), without
an inverse physical transfer or a physical spectral gap.

An alternative exact evaluation uses the already proved physical
strip identity

\[
T_{B_0}^{(4)}=-T_{\partial_0^cS_0}^{(4)}-mT_\chi^{(4)}.
\tag{20}
\]

If (20) is used, its derivative is
\(-\partial T_{\partial_0^cS_0}^{(4)}
-m\partial T_\chi^{(4)}-(\partial m)T_\chi^{(4)}\).
The last term must remain. Equation (20) follows after the complete
physical Ward integration; it does not authorize deleting the
cubic polynomial before that integration.

Under a common positive scalar normalization of every full thermal
factor, the numerator and denominator of (3) scale identically.
Thus (7), all first marks, and (16) retain the cancellation of the
original partition before estimation. A differentiable shift by
a real multiple of \([\partial_0^cT_0]\) still cancels identically
from the new tensor and its full derivative. A differentiable
longitudinal shift instead contributes (10) and its full derivative.

## 5. Concrete sufficient costs for actual endpoint tuning

The original exact identities and [the physical defect theorem][defect]
give, without assuming a value of the mixing quotient,

\[
2\delta
=c_1\partial_0^cc_1-c_2\partial_0^cc_2+c_1b_2-c_2b_1.
\tag{21}
\]

The original transverse Gram supplies

\[
|c_1b_2-c_2b_1|
\le\sqrt{c_2^2-c_1^2}\,
\sqrt{c_2\ell_2(\mathcal G^{B_0,B_0})-b_2^2}.
\tag{22}
\]

Suppose the following two actual quantitative estimates were proved
at the prescribed coupling for every sufficiently large admitted
cutoff. First, throughout the original mass cap,

\[
\sqrt{c_2^2-c_1^2}\,
\sqrt{c_2\ell_2(\mathcal G^{B_0,B_0})-b_2^2}
\le\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{2}.
\tag{23}
\]

Second, at both original endpoints \(m=\pm1/2592\),

\[
\begin{aligned}
&\sqrt{c_2^2-c_1^2}\,
\Big[
\ell_2(\mathcal G^{\partial_0^cT_0,\partial_0^cT_0})
\ell_2(\mathcal G^{B_0,B_0})
-\{\operatorname{Re}\ell_2(
\mathcal G^{\partial_0^cT_0,B_0})\}^2
\Big]^{1/2}\\
&\hspace{50pt}\le
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{20736}.
\end{aligned}
\tag{24}
\]

The accepted strict physical Wronskian is positive throughout the
cap. Hence (21)–(23) imply

\[
\delta\ge
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{4}>0.
\tag{25}
\]

Combining (9), (24), and (25) then gives exactly

\[
|\widehat\mu|\le\frac4{20736}=\frac1{5184},
\quad
\mathfrak m(1/2592)\ge\frac1{5184},
\quad
\mathfrak m(-1/2592)\le-\frac1{5184}.
\tag{26}
\]

Continuity on the nonzero-determinant cap would therefore give an
admissible original root at each required cutoff. Its original
scaled mass is exactly zero. Neither uniqueness nor a bound on the
mixing quotient is needed. If a first-response bound (16) is also
strictly less than one for \(\partial_m\), then (17) gives a
positive mass slope; this is an optional consequence, not an added
B08.3 requirement.

Equations (23)–(24) are sufficient, not necessary. Another complete
actual numerator or residual argument may instead meet B08.3.
The present note proves none of these two quantitative assumptions
on the required sequence \(g_N^2=K_0/\log N\). Existing absolute
source bounds do not estimate these Grams at the full current
Wronskian scale. Thus this note identifies complete physical
suppliers which would close the gate, while leaving the gate open.

## 6. Verification boundary

The adjacent verifier checks the two-history signs, full real Gram
identity, all six first-mark terms, normalized quotient derivative,
both parameter-dependent affine directions, and the exact rational
endpoint costs. Complex four-spinor algebra fixtures retain all their
coordinates. They are finite algebra checks, not an evaluation of a
physical compact integral or a substitute for (23)–(24).
Independent analytic review is required. No formal proof-assistant
verification or external human refereeing is claimed.

[condition]: sources/original_condition.md
[response]: sources/physical_connected_first_response.md
[ward]: sources/current_and_ward.md
[defect]: sources/physical_defect_gram.md
[strict]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md
