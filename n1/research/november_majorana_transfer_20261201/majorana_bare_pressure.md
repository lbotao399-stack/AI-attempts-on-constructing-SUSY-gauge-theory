# Independent reproduction of the existing bare pressure bound

Date: 2026-12-01. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, `/root/qcd_transfer`. Independent AI scope review:
`/root/construction_review` (recorded separately).

Route: the existing Wilson--Majorana regulator for untwisted four-dimensional
N=1 SU(2) supersymmetric Yang--Mills theory. Interfaces: C18 and C14.
Project input: `319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46`.
This note independently reproduces an existing finite-cutoff,
gauge-integrated normalization estimate using the November saturation
argument. It supplies no new C14 or C18 bound and no score increase.

## 1. Exact donor and project inputs

The November massive-QCD submission is pinned at
[`yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/tree/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7).
Its saturation argument is explicit in:

- [`proof/YM/Massive/Finite/Minors.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Minors.lean),
  `minor_value`, line 63: an undivided complete insertion is a complementary
  minor, including at singular full Dirac matrices.
- [`proof/YM/Massive/Finite/Checker.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Checker.lean),
  `measure` and `expectation`, lines 64 and 75: filling a site cover removes
  every hopping term incident on that cover inside the inserted integral.
- [`proof/YM/Massive/Finite/Squares.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Squares.lean),
  `raw_reflection` and `schwarz`, lines 57 and 92.
- [`proof/YM/Massive/Finite/Chess.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Chess.lean),
  `reflecting` and `tiles`, lines 180 and 216.
- [`proof/YM/Massive/Finite/Strict.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Strict.lean),
  `pressure`, `lower` and `nonzero`, lines 109, 128 and 136. These give the
  bare Dirac normalization bound with exponent twelve per flavor and site.
  The lemma allows any number of flavors and arbitrary real masses, with
  nonnegative gauge coupling, even side length at least four; its strict
  positivity conclusion additionally excludes onsite mass value zero
  (`m_i = -4`). The six-flavor construction is a specialization. The file
  distinguishes bare pressure from pressure after scalar extraction at
  later scales.

The proof below adapts that saturation strategy to the existing Majorana
source algebra. It uses the actual temporal boundary condition. The donor's
four-direction antiperiodicity is documented in
[`QCD@9b2971888b9d525431bdb398ae2cb3ac33bf28e5:docs/assessment.md`](https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/assessment.md),
line 100. Our spatial directions remain periodic.

The project ingredients, at the project input above, are:

- [`n1/research/continuum_20261124/all_slab_majorana_transfer.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46/n1/research/continuum_20261124/all_slab_majorana_transfer.md),
  equations (2)--(10): the direct one-Majorana coherent calculation, fixed
  Berezin orientation and positive complete local Fock density.
- [`n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md),
  equations (1)--(5): canonical mass normalization and the equivalent positive
  transfer with the gauge convolution on its two sides.
- [`n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md),
  sections 2 and 5, especially equations (4), (8), (9), (20)--(24): the
  complete source map, reflection/adjoint identity, physical thermal trace
  and Schatten Holder inequality. This is an existing copied input, whose
  original attribution is retained.

No donor compilation or full construction replay was performed here.

The estimate itself was already proved, for every positive temporal extent,
in [`n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md),
equations (4)--(7). That proof uses a comparison on the entire Fock space
and the leading mass coefficient of the complete Pfaffian polynomial.
It removes no physical state. It is explicitly imported as equation (37)
of [`n1/research/cliff40_20261126/18/terminal_normalization.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46/n1/research/cliff40_20261126/18/terminal_normalization.md).
Our argument below has the narrower even-temporal-extent hypothesis.

## 2. Statement in the original regulator

Keep the canonical Wilson operator, compact SU(2) Wilson gauge measure,
one adjoint Majorana field, periodic spatial directions and antiperiodic
temporal direction. Let the existing spatial site count be `V_s`, the
temporal extent `N_t` be positive and even, and `V=V_s N_t`.
Use the original orientation in which the unit onsite Majorana Gaussian
has integral one. Write `Z_m` for the full signed partition function and
`Z_g` for the pure-gauge partition function with exactly the same gauge
action and boundary conditions.

For every `m>-1` and nonnegative Wilson gauge coupling parameter,

\[
\boxed{ Z_m\ \ge\ Z_g(1+m)^{6V}>0. }
\tag{1}
\]

In particular, throughout the already declared mass window,

\[
 |m|\le\frac1{2592}
 \quad\Longrightarrow\quad
 \boxed{\frac{Z_m}{Z_g}\ge
       \left(\frac{2591}{2592}\right)^{6V},\qquad
       \frac1V\log\frac{Z_m}{Z_g}
       \ge6\log\frac{2591}{2592}.}
\tag{2}
\]

The original physical Pfaffian can vanish or have either sign at individual
gauge configurations. The lower bound is on its complete gauge integral.

## 3. Complete saturation is an original physical source

The spinor and adjoint-color space at a site has twelve Majorana generators.
Use the following particular member of the existing source class at one
time slice:

\[
 \mathcal O
 =\prod_{x\ \mathrm{in\ the\ slice}}
   \frac1{6!}\left(\frac12\chi(x)^TC\chi(x)\right)^6.
\tag{3}
\]

Every site factor is the complete top coefficient of its unit onsite
Gaussian: the sixth power has the positive sign in the expansion of the
negative-action exponential. Thus its oriented onsite Berezin integral
is exactly one. This polynomial is gauge invariant and even; it is
retained as an insertion in the full original algebra.

Its reflected copy has the same coefficient. The site reflection matrix
`-C gamma_0` has determinant one in the four-spinor space, hence also after
including all three adjoint colors. Reversing the twelve generators
gives `(-1)^(12*11/2)=1`. For a complete slice the same calculation is
`(-1)^(12 V_s(12 V_s-1)/2)=1`. Moving a temporal seam can contribute a
minus sign to each generator; its total power is `12 V_s`, again even.
Consequently the exact source involution fixes (3).

Inserting (3) at every time gives, for each fixed gauge configuration,
the top coefficient of every Majorana variable. All nonconstant factors
of the fermion exponential then vanish in the inserted product. Therefore

\[
 \int dU\,e^{-S_g(U)}\int[d\chi]\,
 e^{-\chi^TCD_W(m;U)\chi/2}\prod_t\mathcal O_t
 = Z_g.
\tag{4}
\]

This is an undivided polynomial identity; it also holds when the original
many-time Pfaffian is zero.

## 4. Alternating saturation and its exact lower bound

Insert (3) on every odd time slice. Since `N_t` is even, every temporal
hopping term meets a saturated endpoint, including the hop across the
thermal seam. In the inserted product those terms vanish. On each even
slice all spatial hoppings remain, with the original twelve spin-color
generators per site. The remaining canonical operator is exactly

\[
 D_3(m;U_t)=(m+4)\mathbf1
 -\sum_{i=1}^{3}\left[
       \frac{1-\gamma_i}{2}T_i
       +\frac{1+\gamma_i}{2}T_i^\dagger\right].
\tag{5}
\]

Thus the unnormalized alternating-source integral is

\[
 \int dU\,e^{-S_g(U)}
 \prod_{t\ \mathrm{even}}
   \frac{\operatorname{Pf}(CD_3(m;U_t))}
        {\operatorname{Pf}(C)}.
\tag{6}
\]

Here the charge-conjugation matrix in each quotient includes the whole
slice. No inverse of the full physical Dirac or Majorana matrix occurs.
The even degree of each saturated slice fixes the factorization sign.

The real adjoint shifts are unitary, including across spatial periodic
boundaries. Hence

\[
 \frac{D_3+D_3^\dagger}{2}
 =(m+4)\mathbf1-\frac12\sum_{i=1}^3(T_i+T_i^\dagger)
 \ge(m+1)\mathbf1.
\tag{7}
\]

For `m>-1`, every singular value of `D_3` is at least `m+1`. Its
Majorana Pfaffian has the onsite orientation and positive real sign:
multiply all spatial hopping terms in (5) by a parameter in `[0,1]`.
The Hermitian lower bound is then `m+4-3t>0` throughout the interpolation.
Gamma-five Hermiticity makes the determinant real; it cannot change its
positive onsite sign without a zero. The Majorana transpose relation and
the fixed onsite orientation likewise keep the Pfaffian quotient
positive. Its square is the determinant. There are `12 V_s` singular
values, so

\[
 \frac{\operatorname{Pf}(CD_3(m;U_t))}{\operatorname{Pf}(C)}
 \ge(m+1)^{6V_s}.
\tag{8}
\]

Multiplication over exactly `N_t/2` unsaturated slices and integration
against the original nonnegative gauge weight yield

\[
 \int dU\,e^{-S_g(U)}\int[d\chi]\,
 e^{-\chi^TCD_W(m;U)\chi/2}
 \prod_{t\ \mathrm{odd}}\mathcal O_t
 \ge Z_g(m+1)^{3V}>0.
\tag{9}
\]

The reduction from `m+4` to `m+1` pays for all three surviving spatial
Wilson hoppings. It is necessary to this transfer of the donor strategy
with the original temporal-only antiperiodic boundary condition.

## 5. The full physical trace closes the estimate

The existing canonical local operator is

\[
 F_m^{\rm can}
 = e^{-c^TA_{\rm can}c/2}\,
     \det B_m\,\Gamma(B_m^{-1})\,
   e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2},
 \qquad B_m\ge(m+1)\mathbf1.
\tag{10}
\]

It is positive on the complete fermion Fock space. For any existing
source polynomial, `F_m^can[source]` is its exact coherent Berezin map,
including every contact coefficient. Let `K` and `v` be the existing
positive gauge convolution and spatial gauge multiplication. The
alternative full transfer is

\[
 K^{1/2}vF_m^{\rm can}[1]K^{1/2}.
\tag{11}
\]

Its physical trace to power `N_t` is exactly `Z_m`. The identity uses
the original physical gauge-invariant Hilbert space and the retained
temporal gauge holonomy. The canonical rescaling is the existing
`F_kappa=(2 kappa)^(6 V_s)F_m^can`, with
`2 kappa=1/(m+4)`; the entire Berezin Jacobian is included.

The corresponding operator with the full insertion (3),

\[
 K^{1/2}vF_m^{\rm can}[\mathcal O]K^{1/2},
\tag{12}
\]

is selfadjoint because the exact source map intertwines the source
reflection with adjoint and (3) is reflection invariant. Positivity of
(12) is not required. Both operators are trace class on the same full
physical Hilbert space: `K` is positive trace class and their local
matrix factors are bounded at each fixed finite volume.

For positive even `N_t`, the `N_t`-th Schatten norm of a selfadjoint
operator, raised to the `N_t`-th power, equals the trace of that power.
By the exact source transport, the value for (12) is the all-saturated
integral (4), namely `Z_g`. The value for (11) is `Z_m`.

Apply the existing Schatten Holder inequality to the trace of the
alternating product of (11) and (12), with `N_t` factors and exponent
`N_t` for each factor. Each kind occurs `N_t/2` times. The exact trace
dictionary identifies the left side with (9). Consequently,

\[
 \left|
 \int dU\,e^{-S_g(U)}\int[d\chi]\,
 e^{-\chi^TCD_W(m;U)\chi/2}
 \prod_{t\ \mathrm{odd}}\mathcal O_t
 \right|^2
 \le Z_m Z_g.
\tag{13}
\]

Combining (9) and (13), with `Z_g>0`, gives exactly

\[
 Z_g^2(m+1)^{6V}\le Z_mZ_g,
 \qquad Z_m\ge Z_g(m+1)^{6V}.
\tag{14}
\]

This argument uses the complete physical trace and original saturated
source polynomial. It does not replace the fermionic theory by a
selected occupation sector, nor use monotonicity of noncommuting
operator powers.

## 6. Independent reflection formulation

The same inequality (13) follows directly from temporal raw reflection
Cauchy--Schwarz. Consider a binary cyclic array of `N_t` slice insertions,
each either `1` or (3), and the absolute value of its raw expectation.
Reflecting either half of the array across a temporal link plane gives
two doubled arrays. Reflection Cauchy--Schwarz bounds the square of the
original cost by the product of their costs.

Among maximizing arrays choose one with the fewest interfaces between
unlike neighboring slice types. If it is nonconstant, put one boundary
of a half-circle at an interface; the other boundary is opposite. If
the two halves contain `a` and `b` interior interfaces and the two cut
boundaries contain `q` interfaces, then `q>=1`. The reflected arrays
have `2a` and `2b` interfaces. Both must still maximize by
Cauchy--Schwarz. The smaller count is at most `a+b`, strictly smaller
than `a+b+q`, a contradiction. Thus a constant array maximizes.

For each slice type, divide its insertion by the positive number
equal to the `N_t`-th root of its constant-array cost plus `epsilon`.
Constant-array costs after this rescaling are at most one, hence so
are all array costs. Letting `epsilon` decrease to zero yields the
geometric-mean chessboard inequality. The alternating array contains
equal numbers of the two types and therefore gives (13).

This proof requires only temporal reflections and works for every
positive even `N_t`; it makes no power-of-two restriction. The temporary
interface counts here have no physical meaning and do not alter any
field or source notation.

## 7. Verification, novelty and next estimate

`verify_majorana_saturation.py` uses exact Gaussian-rational arithmetic
and all four spinor and three adjoint-color entries of the original
Wilson operator on a periodic one-site spatial torus. It checks:

- Two- and four-slice thermal tori, noncommuting compact adjoint links,
  and all three masses `-1/2592`, `0`, `1/2592`.
- Complete alternating saturation, its exact spatial factorization,
  its mass lower bound, and independence from arbitrary temporal links.
- The all-saturated coefficient, including its normalization and sign.
- Sixth mass differences divided by `6!=720`, independently extracting
  the complete twelve-field site coefficient from the uninserted
  full Pfaffian polynomial.
- A singular original thermal gauge background: the full Pfaffian is
  zero while the complete alternating-saturation coefficient is one.
  This rejects a pointwise version of (1).
- The exact free thermal Pfaffian
  `((1+m)^N_t+1)^6` for `N_t=1,2,3,4`, preserving the distinction between
  the even-extent theorem and the finite free checks.

Run from this directory with SymPy 1.14.0:

```sh
python -I -B verify_majorana_saturation.py > majorana_saturation_receipt.json
```

The finite program checks coefficient identities; the all-volume
gauge-integrated estimate is the analytic argument (3)--(14).

The result is an independent donor-based reproduction of
`wilson_mass_normalization.md`, equation (7), and
`terminal_normalization.md`, equation (37). The earlier proof is stronger
in temporal geometry because it applies to all positive temporal extents.
The independent contribution here is the audited transfer of the donor's
complete-source saturation mechanism and exact original-Majorana checks;
it is not a new normalization supplier. The complete nonlinear endpoint
budgets in `terminal_normalization.md`, equations (38)--(40), are also
already established conditional results.

The remaining C18 estimate is a lower normalization bound after the
actual repeated gauge--Majorana blocking and prescribed vacuum-scalar
extractions, paid in terminal physical volume with the complete source
family. Bound (2) is exponential in the original fine volume. It does
not itself bound the absolute-Pfaffian partition ratio uniformly, tune
the gluino mass, establish repeated C15 membership, or produce a
continuum hierarchy. No whole milestone or scientific score increase is
claimed for this independent reproduction. The concrete missing supplier
is admission of the actual generated zero-source soul to equation (38),
together with the full original source norm required for equation (40),
after the actual accumulated vacuum scalar has been retained.
