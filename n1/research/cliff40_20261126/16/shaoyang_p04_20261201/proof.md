# Actual-source matching, transverse Ward zeros, and propagation at one regulator

Guo Shaoyang; ChatGPT, GPT-6 Astra Pro, with separately tasked agents
`source_matching`, `transversality`, and `independent_review`.
2026-12-01, Asia/Shanghai. Input main
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Bounded output for Issue #150 / `cliff40-16`, Wilson–Majorana, frozen B08.

## 1. Scope and inherited results

Keep the original compact SU(2) Wilson gauge action, one adjoint
Wilson–Majorana field, both original trace contractions, and every source
and contact. At one fixed original regulator,

\[
 V=N^4,\quad 3\mid N,\quad N\ge6,\quad t=N/3,\quad
 m\in I=[-1/2592,1/2592],\quad \beta=4/g^2>0,
\]
\[
 S=\beta S_W/4+\tfrac12\lambda^T C D_W(m)\lambda,
 \qquad S_W=2\sum_p(2-\operatorname{tr}_{\bf2}U_p).
 \tag{1}
\]

Links are periodic; gluinos are spatially periodic and temporally
antiperiodic. The oriented Berezin measure is the original `d_C lambda`.
The fixed output coupling below is denoted `mathcal C` to distinguish it
from the charge-conjugation matrix `C`. It must be the actual coupling of
one complete admitted construction. No identification of a tagged kernel
with the canonical 81-path law, or of beta with a differently normalized
pure-gauge coordinate, is assumed.

Write the complete even source polynomials as

\[
 O_{s,i}=\ell_i[(\partial_0^cS_0)_t\chi(0)],\quad
 O_{\tau,i}=\ell_i[(\partial_0^cT_0)_t\chi(0)],\quad
 O_{c,i}=\ell_i[\chi_t\chi(0)],\qquad i=1,2,
 \tag{2}
\]

where `ell_1(G)=tr(CG)` and `ell_2(G)=tr(C gamma_0 G)` retain the
original spinor slots and ordering. Here
`chi=sum_a gamma(F^a) lambda^a`,
`T_0=sum_(i,a) gamma_i F_(0i)^a lambda^a`, and
`S_0=sum_a gamma(F^a) gamma_0 lambda^a`, with all six clover planes.
Timeslice sums, central differences, both external legs, all internal
field modes entering the original timeslice observables,
and the thermal seam signs are retained. No source row is projected out.

A hat denotes the **unnormalized full original integral**; e.g.
`hat s_i = integral O_(s,i) exp(-S)`. Define

\[
 p=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
 \qquad
 \widehat\delta=\widehat c_1\widehat\tau_2-
                 \widehat c_2\widehat\tau_1,
 \qquad \mathfrak m=p/\widehat\delta.
 \tag{3}
\]

The raw amplitudes exist and are real and differentiable throughout the
finite physical parameter domain, including physical Dirac-kernel strata.
The original thermal normalization is positive there. The quotient is
only defined where `hat delta != 0`.

These definitions, reality, raw quotient cancellation and original marks
are inherited from [B08] and [C13]. [Terminal] already states that the
original quadratic sources have four-gluino mass marks, gives the
full-window root-stability theorem, and cancels denominator derivatives
in root sensitivity. [C13] already gives the fixed-output Schur identity,
the complete defect contact, and the distinction between scalar output
mass and original Ward mass. [Transport] already preserves the complete
source functional. None of these facts is claimed as a new construction.

The new quantitative result is Theorem 2 below: a complete-source
comparison on the original interval, with derivative and determinant
control only on **all possible numerator-zero locations**. Its analytic
proof applies to the actual amplitudes (2); its signed premises are
explicit suppliers, not consequences of finite verification.

## 2. Ward matching as a transverse source residual

Work where `hat delta != 0`. Treat the two contractions as real column
vectors, put `B=[hat c,hat tau]`, and let

\[
 \ell=(1,0)B^{-1}
     ={(\widehat\tau_2,-\widehat\tau_1)\over\widehat\delta}.
 \tag{4}
\]

For a proposed scalar terminal coordinate `U`, let `v=z U` be its
**supplied** conversion into original lattice-mass units. For any real
differentiable mixing coefficient `A_0`, form the actual source residual

\[
 e=\widehat s+v\widehat c+A_0\widehat\tau.
\]

The exact matching and its fully differentiated version are

\[
 \boxed{\mathfrak m-v=-\ell e,\qquad
 D(\mathfrak m-v)
   =-\ell\{De-(DB)B^{-1}e\}.}
 \tag{5}
\]

Here `D` is the true parameter derivative being compared, in particular
the fixed-output derivative of Section 3. All kernel, reference,
normalizer, source and coordinate dependence is included.

**Proof.** By (3), `hat s+mathfrak m hat c+A hat tau=0`, where
`A=(hat s_1 hat c_2-hat s_2 hat c_1)/hat delta`. Thus
`B^(-1)e=(v-mathfrak m,A_0-A)^T`, proving the first formula.
Differentiate `B^(-1)B=1` to obtain
`D ell=-ell (DB)B^(-1)`, proving the second. Explicit expansion gives

\[
 De-(DB)B^{-1}e
 =D\widehat s+\mathfrak m D\widehat c+A D\widehat\tau
   +(Dv)\widehat c+(DA_0)\widehat\tau.
\]

The last term is annihilated by `ell`; no derivative of the mixing
coefficient has been dropped. This is a source-level version of the
matching residual in [C13, (21)], with its moving basis fully included.

An exact useful error norm is

\[
 |\mathfrak m-v|
 ={\operatorname{dist}(\widehat s+v\widehat c,
                         \operatorname{span}\widehat\tau)
    \over
    \operatorname{dist}(\widehat c,
                         \operatorname{span}\widehat\tau)}.
 \tag{6}
\]

It allows an arbitrarily large error parallel to the mixing current.
The numerator and denominator are integrated source quantities, not
pointwise positive field functions. The matching budgets
`|ell e|<=eta_0` and
`|ell{De-(DB)B^(-1)e}|<=eta_1` imply the corresponding value and
derivative errors exactly. They do not become small merely because an
unmarked action remainder or a local first-momentum jet is small.

For a common differentiable invertible row change `T`,
`B_new=T B`, `e_new=T e`, and `ell_new=ell T^(-1)`. Direct multiplication
gives

\[
 De_{\rm new}-(DB_{\rm new})B_{\rm new}^{-1}e_{\rm new}
 =T\{De-(DB)B^{-1}e\}.
 \tag{7}
\]

Thus both scalar expressions in (5) are invariant, including all
derivatives of `T`. A common nonzero scalar, including conversion
between raw and normalized sources, is a special case. Individual
Euclidean norms are not invariant; the ratio (6) is. Dropping the
`DB` term can even reverse a computed slope (Section 7).

Exact blocking preserves the complete integrated source amplitudes and
hence the Ward quotient (3). Identifying an
extracted scalar action coordinate `U` with that quotient still needs
(5), with the **complete original-source descendants**. No value or
positivity of `z` is assigned from a free pole in this packet.

## 3. Actual-source Schur response

Let the actual complete output coupling `mathcal C(beta,m)` be jointly
real `C1` on a common admitted neighborhood of the rectangle. A
sufficient inherited graph condition, as in #241, is a fully admitted
rectangle `[beta_-,beta_+] x J`, `J=[a,b] subset I`, with

\[
 \mathcal C_\beta\ge a_C>0,\qquad
 \mathcal C(\beta_-,m)<\overline{\mathcal C}
                    <\mathcal C(\beta_+,m)\quad(m\in J).
 \tag{8}
\]

The IVT and IFT give one graph `beta=B(m)` at the prescribed output
coupling. A separately supplied admitted `C1` graph, parameterized by the
original bare `m` and with `mathcal C_beta != 0` throughout, also suffices. Constructing
the actual admitted histories is a remaining physical input; (8) is not
obtained from a trial reset Jacobian. Define on this graph

\[
 r={\mathcal C_m\over\mathcal C_\beta},\quad
 D=\partial_m-r\partial_\beta,\quad
 H=\Sigma-rE,\quad
 \Sigma=\tfrac12\sum_y\lambda_y^TC\lambda_y,
 \quad E=S_W/4.
 \tag{9}
\]

The original polynomials (2) have no explicit `beta,m` dependence. For
`X=s,tau,c`, put `hat q_(X,i)=widehat(O_(X,i) H)`. Direct differentiation
of the original integral gives `D hat X_i=-hat q_(X,i)`. Consequently,
**everywhere on the admitted graph**, including where the quotient has
a pole,

\[
 Dp=\widehat\tau_2\widehat q_{s,1}
    -\widehat\tau_1\widehat q_{s,2}
    +\widehat s_1\widehat q_{\tau,2}
    -\widehat s_2\widehat q_{\tau,1}.
 \tag{10}
\]

At a physical Ward zero,

\[
 \boxed{
 D\mathfrak m={Dp\over\widehat\delta}
 ={\mathcal C_\beta p_m-\mathcal C_m p_\beta
    \over\mathcal C_\beta\widehat\delta}.}
 \tag{11}
\]

Neither `D hat delta` nor a marked `c_i` amplitude is needed for (10)
or (11). Their unmarked values remain essential. The only current marks
in (10) are the complete original degree-four `O_X Sigma` and
degree-two `O_X E` polynomials, with all sites and coincident terms.
Their exact blocked descendants generally have **arbitrary retained
degree**; this statement licenses no degree truncation after blocking.

For clarity, the normalized current form is also useful. Set
`R^S_i=O_(s,i)+A O_(tau,i)+mathfrak m O_(c,i)` and
`w(Y)=tau_1 Y_2-tau_2 Y_1`. Then `mean R^S_i=0`, and

\[
 D\mathfrak m=-{w(\langle R^S H\rangle)\over\delta}.
 \tag{12}
\]

At a zero the last term of `R^S` vanishes. The coefficients in an
insertion are evaluated at that point; their derivatives were eliminated
by the two-channel identity, not frozen along a neighborhood.

### The cubic defect contact is retained exactly

Let `O_(b,i)=ell_i[B_(0,t) chi(0)]`,
`R^B_i=O_(b,i)-A O_(tau,i)-(mathfrak m-m)O_(c,i)`, and
`Q_i=R^S_i+R^B_i=O_(s,i)+O_(b,i)+m O_(c,i)`. The original separated Ward
identity gives `mean Q_i=0`. Its full derivative in (9) is

\[
 \langle Q_iH\rangle=c_i-r\langle\partial_\beta O_{b,i}\rangle.
 \tag{13}
\]

In the original normalization, `partial_m B_0=0` and the entire cubic
term of `partial_beta B_0` is `-1/beta^2` times the original link-derivative
bracket [C13, (7)–(8)]. Substituting (13) in (12), using `w(c)=-delta`,
gives exactly

\[
 D\mathfrak m
 =1+{w\{\langle R^B H\rangle
                 +r\langle\partial_\beta O_b\rangle\}\over\delta}.
 \tag{14}
\]

This is [C13, (15)]; replacing `E` by `E-6V` there is valid because
each residual has zero mean. The leading `1`, the coupling contact,
and the complete six-field defect marks are accounted for. Rewriting
them as original current marks uses an exact differentiated Ward
identity, not an omitted interaction or a positivity claim.

## 4. The zero-set criterion and a quantitative source certificate

**Lemma 1 (orientation at zeros).** If a real `C1` function `f` on a
compact interval has `f(a)<0<f(b)` and `f'(x)>0` at every zero, then
it has exactly one zero. No sign of `f'` away from its zeros is required.

**Proof.** IVT gives a zero. Every zero is isolated and crosses from
negative to positive. Infinitely many zeros would accumulate at an
interior zero, contradicting its positive derivative; nonzero endpoints
exclude endpoint accumulation. Two successive upward crossings are
impossible by continuity. Therefore there is exactly one. Strict
positivity cannot be replaced by nonnegativity.

For the physical quotient this can be applied wherever it is defined
on the entire interval. The following version applies to the raw
numerator, so it does not require a quotient through irrelevant poles.

**Theorem 2 (complete-source candidate-set certificate).** Work on the
same actual graph (8) and original interval `J`. Let `p_0` be a real
`C1` reference numerator in the same source convention, or any rigorous
approximation to the complete raw numerator. Let `e_P>0` and suppose

\[
 |p-p_0|\le e_P\quad\hbox{on all of }J,
 \qquad
 \sigma p_0(a)<-e_P,\quad\sigma p_0(b)>e_P,
 \qquad \sigma\in\{-1,1\}.
 \tag{15}
\]

Define the **entire** candidate set on the actual graph by

\[
 T=\{m\in J:|p_0(B(m),m)|\le e_P\}.
 \tag{16}
\]

Assume on all of `T`,

\[
 \sigma Dp_0\ge d_0>e_1\ge |D(p-p_0)|,
 \qquad \sigma\widehat\delta\ge d_\delta>0.
 \tag{17}
\]

Then `p` has exactly one zero `m_*` in `J`; it is an actual original
Ward zero. The reference numerator has exactly one zero `m_0` in `J`,
and

\[
 \boxed{|m_*-m_0|\le {e_P\over d_0},\qquad
 D\mathfrak m(m_*)\ge
      {d_0-e_1\over|\widehat\delta(m_*)|}>0.}
 \tag{18}
\]

A cap `|hat delta|<=D_max` on `T` gives the explicit Schur lower bound
`(d_0-e_1)/D_max`. At the reference root,

\[
 |\mathfrak m(m_0)|\le e_P/d_\delta.
 \tag{19}
\]

The determinant condition can be checked by a reference determinant:
`sigma hat delta_0>=d_ref>e_delta>=|hat delta-hat delta_0|` on `T`,
in which case `d_delta=d_ref-e_delta` is valid.

**Proof.** At any actual zero, the global error in (15) implies
`|p_0|<=e_P`; thus every possible zero lies in `T`. On such a zero
`sigma Dp>=d_0-e_1>0`. The endpoint inequalities preserve the opposite
signs of `sigma p`. Lemma 1 applied to this continuous raw numerator
gives exactly one zero; (17) makes it a physical Ward zero.

For each `y in [-e_P,e_P]`, apply Lemma 1 to `sigma p_0-y`. All its
zeros are in `T` and have derivative at least `d_0`; its endpoints
have opposite signs. Hence each such level has exactly one preimage.
These preimages form one interval, with increasing inverse `m(y)` and
`dm/dy<=1/d_0`. Both `m_0` and `m_*` belong to that interval.
Integrating proves the first part of (18). Equation (11) proves its
second part, and (15) at `m_0` proves (19).

For `e_P=0`, use `p=p_0` and the strict zero-set derivative test
directly; the two roots coincide.

This does **not** narrow the original tuning interval or move its
endpoints. The error bound holds on all of `J`, so it excludes roots
from `J \\ T` rather than simply ignoring that complement.
`hat delta` may vanish outside `T`; the proof applies IVT to `p`, not
to a quotient across a pole. Endpoint inputs in this stronger form
are signed **numerator** inputs. Opposite quotient signs cannot be
converted to (15) without tracking their denominator signs.

All complete physical source/history conditions still hold on the
original graph or rectangle. A separate admitted-map theorem that
requires a nonzero Ward determinant on a larger domain keeps that
premise. Theorem 2 does not remove another theorem's assumption by
renaming a domain. Uniqueness is within `J`, not within all of `I`
when `J` is a proper subinterval.

### Direct rectangle implementation

One need not solve the coupling graph numerically to check the certificate.
On its enclosing rectangle intersected with `|p_0|<=e_P`, bound

\[
 K_0=\mathcal C_\beta(p_0)_m-\mathcal C_m(p_0)_\beta.
\]

If `mathcal C_beta<=A_C` and `sigma K_0>=k_0>0`, take
`d_0=k_0/A_C`. If partial-derivative errors are `E_m,E_beta` and
`|mathcal C_m/mathcal C_beta|<=R_C`, take
`e_1=E_m+R_C E_beta`. This uses the true output derivative. No
derivative of `r` appears in this first-order test.

## 5. Explicit complete-source error prices

Both actual and reference amplitudes must be evaluated on the same
actual graph. Suppose their channelwise caps are `M_s,M_tau,M_c` and
value errors are `epsilon_s,epsilon_tau,epsilon_c`. Product subtraction
gives valid prices

\[
 e_P=2(M_\tau\epsilon_s+M_s\epsilon_\tau),\qquad
 e_\delta=2(M_\tau\epsilon_c+M_c\epsilon_\tau).
 \tag{20}
\]

For the `s,tau` directional jets let the caps be `M_Ds,M_Dtau` and
errors `epsilon_Ds,epsilon_Dtau`. On the candidate set,

\[
 e_1=2(M_\tau\epsilon_{Ds}+M_{Ds}\epsilon_\tau
       +M_{D\tau}\epsilon_s+M_s\epsilon_{D\tau}).
 \tag{21}
\]

For uniform caps `M_0,M_1` and errors `epsilon_0,epsilon_1`, these
are `e_P=e_delta=4 M_0 epsilon_0` and
`e_1=4(M_0 epsilon_1+M_1 epsilon_0)`. They follow from two value
products and four derivative products; no derivative error for `c_i`
is used. Sharper signed determinant errors may replace (20)–(21).
This is not a claim of a dimensionless numerical speedup over the
different full-quotient margin in [Terminal].

For the proposed coordinate comparison of Section 2, the exact scalar
numerator error is

\[
 p-v\widehat\delta=e^{(2)}\widehat\tau_1-e^{(1)}\widehat\tau_2
                 =-\widehat\delta\,\ell e.
 \tag{22}
\]

Here `e^(1),e^(2)` are the two components of the vector residual from
Section 2. The raw determinant equality is defined even where
`hat delta=0`; the final expression using `ell` is only used where
`hat delta!=0`. This identity
can give a much sharper error than an absolute six-channel cap: a
parallel mixing error contributes exactly zero. Its derivative must
still include the moving basis as in (5). Choosing
`p_0=v hat delta` is allowed only after certifying these errors and
its true directional derivative; exact transport does not supply them.

The error prices concern the complete integrated source functionals.
They include all induced source terms and compensation. If normalized
amplitudes are used instead, all data and their derivatives must use
that one convention; exact scalar cancellation does not authorize
mixing raw and normalized errors.

## 6. Actual root families and the original scale

Let `h in [0,1]` parameterize a family of complete
admitted histories at the **same original regulator N**, with the same
output target. Require `mathcal C(beta,m,h)` and `p(beta,m,h)` to be
jointly `C1` on a common neighborhood of the admitted family, with
one-sided continuation at the endpoints of the `h` interval.
Assume Theorem 2 for every `h` with the required common
domains and strict margins. Its unique roots patch by the IFT to an
actual `C1` family `(beta_*(h),m_*(h))`. At each root,

\[
 \boxed{\frac{dm_*}{dh}
 =-{\mathcal C_\beta p_h-\mathcal C_h p_\beta
       \over\mathcal C_\beta p_m-\mathcal C_m p_\beta},\qquad
 \frac{d\beta_*}{dh}
 =-{\mathcal C_m\,dm_*/dh+\mathcal C_h\over\mathcal C_\beta}.}
 \tag{23}
\]

**Proof.** Differentiate `mathcal C=target` and `p=0`, and solve
the two-by-two linear system. Its determinant is nonzero by (17).
Local branches agree by uniqueness, giving the whole family. If the
denominator in the first quotient has modulus at least `k` and its
numerator modulus at most `L` along the root family, then
`|m_*(h_1)-m_*(h_0)|<=L|h_1-h_0|/k`. These bounds need only be
proved along actual roots. They do not follow from a bound at one
reference root.

The original complete-source transport preserves (3) at every admitted
blocking depth after final integration. If `h` only changes that exact
representation and preserves the same output observable, then `p_h=0`
(or a common scalar multiple of `p`) and `mathcal C_h=0`; hence (23)
gives no drift of the physical root. Kernel and reference normalizer
derivatives must cancel in this **fully integrated** identity. They
need not vanish under an incoming conditional law at fixed outgoing
field. Products of separately transported insertions cannot replace
the transported source product or its contacts.

If `h` changes the actual interaction, every member of that complete
comparison family must be specified and admitted independently; keeping
the same regulator does not itself meet the original Wilson action
contract. Its mark contains the full change and can have higher
fermion degree. The four-original-field
statement for the bare `m,beta` directions in Section 3 does not bound
arbitrary interaction derivatives. If the output coordinate itself
changes, the `mathcal C_h` term in (23) must be paid.

At a reference root (19) gives the original physical price

\[
 \boxed{N|\mathfrak m_N(m_{0,N})|
          \le {N e_{P,N}\over d_{\delta,N}}.}
 \tag{24}
\]

Exact correction to `m_*,N` makes that residual zero at each regulator.
It does not supply uniform locality, source domains, all-depth
admission, or a comparison between different `N`. In particular a
vanishing raw numerator error is insufficient when the signed source
determinant also vanishes. The fixed-output prescription remains the
one requested here; no equivalence to a prescribed bare logarithmic
coupling calendar is claimed.

## 7. Exact controls and the two failed routes

All controls below are finite algebra or explicitly specified finite
integrals. None is asserted to be the original four-dimensional measure.
Their role is to reject invalid proof implications and verify the
constants in the stated theorems.

### 7.1 A certificate that full-window monotonicity rejects

On `J=[-3/4,3/4]`, take `p_0=x(1-x^2)`, `p=p_0-1/50`.
The global error is `e_P=1/50`. Outside `|x|<1/10`,
`|p_0|>=7/160>e_P`. On the entire candidate set,
`p_0'>=97/100`, so `d_0=97/100`, `e_1=0`, and

\[
 |x_*-0|\le2/97,\qquad 1/50<x_*<1/49.
\]

Both endpoint derivatives are `-11/16`; full-window monotonicity fails.
With `hat delta=1-4x^2`, the quotient even has poles at `+/-1/2`
outside the candidate set, while `hat delta>=24/25` on that set.
Theorem 2 still certifies its unique quotient zero.
Exact rational Sturm calculations also test 45 affine perturbations,
both determinant signs, and common scalar changes.

### 7.2 Necessary hypotheses really are necessary

- **Strict orientation:** `p=x(x^2-1/4)^2` has three zeros and
  nonnegative derivative at every zero. Nonnegative is insufficient.
- **Entire candidate set:** `p_0=x`, `p=x+T_21(x)/4` on `[-1,1]`
  has value error at most `1/4`, endpoints `+/-5/4`, and actual
  derivative `25/4>0` at the reference root `0`, yet has **five**
  zeros, all inside `|p_0|<=1/4`. Exact Sturm division verifies
  their number. Checking only the favored root misses four others.
- **Global value comparison:** `p_0=x`, `p=x(1-4x^2)^2` satisfies
  small value and derivative errors on `|x|<=1/10` but has additional
  zeros at `+/-1/2`. The full-interval value bound cannot be replaced
  by a local one.
- **Moving basis:** `c=(1,0)`, `tau=(u,1)`, `s=(-u,-2)` gives
  `delta=1`, `mathfrak m=-u`. Omitting the motion of `(1,-u)` in
  (4) falsely reports slope `+1` at zero; the correct slope is `-1`.
  These are formal source arrays, not unmarked physical insertions
  in the original fixed source frame.
- **Parallel error:** `c=(1,0)`, `tau=(0,1)`, and source vectors
  `(-u,0)` and `(-u,-M(1+u))` have the same Ward mass `u` for every
  `M`. The transverse residual in (5) vanishes despite arbitrarily
  large absolute source differences.
- **Same output coupling:** for identical bare source quotient
  `mathfrak m=beta+m-Cbar-a`, `Cbar=1`, `a=1/10368`, the graph
  `mathcal C=beta=Cbar` has root `a`, while
  `mathcal C_0=beta+m/2=Cbar` has root `2a`. Bare source error is
  zero. A common source convention alone does not identify the two
  output-coupling graphs; both roots lie in the original numerical
  mass cap.
- **Original physical scale:** raw data `p_N=1/N^5`,
  `hat delta_N=1/N^4` give `N mathfrak m_N=1`. A rapidly vanishing
  raw numerator alone does not meet the original prescription.

### 7.3 Positivity does not supply the Schur sign

Use twelve ordered Grassmann generators, six pairs, and oriented
top integral one. In two gauge states the pair coefficients are

\[
 (m+1,m+1,m+1,m+1,m+1,m+1),\quad
 (m+1,m+2,m+1,m+1,m+1,m+1),
\]

with weights `1,q=exp(-beta)`. The action is
`sum_j a_j theta_(2j-1) theta_(2j)`; define
`O_j=-theta_(2j-1)theta_(2j)`. Then the vacuum Pfaffians are
`product a_j>0`, the raw insertion is `product_(k!=j) a_k`, and
the complete mass mark is `Sigma=-sum_(j=1)^6 O_j`.
Choose fixed quadratic sources `tau_1=O_3`, `c_2=-O_3`,
`s_2=(+1,-1)O_1`, and the other three sources zero. Direct integration
gives

\[
 \mathfrak m={m+1-q(m+2)\over m+1+q(m+2)}.
\]

At `m=0,q=1/2`, the root has `mathfrak m_m=1/4` and
`mathfrak m_beta=1/2`. For the specified finite coordinate
`mathcal C=beta+alpha m`,

\[
 D\mathfrak m=(1-2\alpha)/4.
\]

It is positive for `alpha=0`, zero for `alpha=1/2`, and negative
for `alpha=1`. At `alpha=1/2`, the second derivative is `-3/8`,
so this is a genuine tangency. In all three cases,
`det partial(mathcal C,m)/partial(beta,m)=1`; the Jacobian involving
the Ward mass is the Schur quantity that changes sign.
The author Pfaffian-minor calculation and a separate full exterior-
algebra calculation retain all six mass pairs and agree exactly.
This finite positive model is **not Wilson theory** and its prescribed
coupling is not the repository's extracted coupling. It only disproves
the implication from positivity and a fixed-bare-coupling slope to the
required Schur sign. It does not disprove that sign for the actual law.

### What failed and what replaces it

First, exact transport or the actual first-step local mass-jet tail
does not identify a scalar action coordinate zero with the separated
original Ward zero. [MassTail] explicitly preserves that gap. Equation
(5) identifies the full transverse source comparison still needed.
Second, positivity does not give the mixed signed mark in (10), as
the finite control above proves for the purported general implication.
The replacement is the conditional source certificate (15)–(18),
which keeps the signed quantity and reduces the domain on which it
must be supplied. It does not manufacture its sign.

## 8. Intake for the existing owners

To apply this packet to the actual path, supply on **one identical law**:

1. A complete admitted original mass interval and fixed-output graph,
   including the negative-mass locality and all physical source domains.
2. Actual `mathcal C_beta,mathcal C_m`; graph coverage is independent
   of the source theorem.
3. A global original-source numerator error and original endpoint
   signs as in (15). This packet does not recompute endpoints.
4. On all of (16), the signed determinant values and the signed
   current-mark derivative margin (17), or an equivalent direct
   certified bound using (10).
5. For a claim uniform in cutoff or depth, those same admissions and
   quantitative constants with the required quantifiers, plus an
   actual comparison between regulators where used.

The conditional implication produces the actual Ward root, not a
coordinate-zero substitute. No listed signed supplier has been proved
for the complete interacting trajectory here. Existing ownership,
scoring, regulator and normalization remain unchanged. No Lean theorem
or external human review is asserted.

## References and attribution

All main-file inputs below are pinned to
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`; exact Git blobs and SHA-256
digests are recorded in `sources.json`.

- **[B08]** `n1/research/team_20261124/b08/README.md`, §§1–4.
  Original condition: Claude Code, `claude-fable-5-2`, for Li Botao.
- **[C13]** `n1/research/cliff40_20261126/13/coupled_physical_response.md`,
  (1)–(24), §6. Original two-parameter response: GPT-6 Astra Pro,
  `physical_mass`, for Li Botao.
- **[Current]** `n1/research/stage30_20261124/wilson/ward/current_and_ward.md`,
  (1)–(5), (15), (19), (21).
- **[Terminal]** `n1/research/stage41_ward_20261124/mass/terminal_ward_root_stability.md`,
  (2)–(4), (5)–(19). Earlier complete-source root theorem:
  GPT-6 Astra Pro, `mass`, for Li Botao.
- **[Residual]** `n1/research/stage45_curved_20261124/mass/ward_residual_and_conditioning.md`,
  §§1–3. Earlier residual and scalar/frame cancellations.
- **[Transport]** `n1/research/stage41_ward_20261124/joint_rg_ward_20261126/study/joint_density_defect_transport.md`,
  §§2–4, and [C13] §6. Complete transport, normalizers and contacts.
- **[MassTail]** `n1/research/cliff40_20261126/16/ward_mass_tail/ward_mass_tail.md`,
  §§5–8. Actual local mass readout and its stated matching limitation.
- **[Bridge]** PR #241 at `04194252743676671b7a84dc607601f5f37af3db`,
  `n1/research/cliff40_20261126/16/shaoyang_bridge_20261201/bridge.md`,
  §§2–5. Comparison target only; open conditional work is not promoted
  to a proved interacting premise.
