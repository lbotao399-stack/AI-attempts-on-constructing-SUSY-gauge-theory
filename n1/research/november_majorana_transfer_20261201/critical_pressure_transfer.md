# Fixed Ward mass and November pressure: a conditional transfer theorem

2026-12-01. Human operator: Li Botao. Mathematical derivation and source audit:
ChatGPT, GPT-6 Astra Pro, construction-review lane.
Project input: 319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46.
Comparison packet: PR268 at 91029a50c1e261704ebd449d13e6248931695687.
Donor: yang-mills-group/OpenAI-QCD-20261104 at
53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7.

This note proves a conditional implication and an exact analytic negative
control. It does not establish its new hypotheses for the interacting
Wilson–Majorana family. All original Grassmann fields, source degrees,
signed integrals, contacts and thermal boundary conditions are retained.
Independent review of the derivation is assigned to the parent lane;
this author does not certify its own review. No score changes are proposed.

## 1. The donor statement and its quantifiers

Use the donor's notation: \(Z_i(z)\) is the actual integrated density at
stop \(i\) on one analytically realized bare-mass family; \(Y_i(z)\) is its
specified accumulated scalar; \(U_i>0\) and \(L_i>0\) are pressure budgets.
[Runs.lean][runs], lines 74–94, requires the same steps and exact
conservation, analyticity, and

\[
 Y_i(z)\ne0\quad (|z|\le2),\qquad
 \left|\frac{Z_i(z)}{Y_i(z)}\right|\le U_i\quad (|z|\le2),
 \qquad
 U_iL_i\le\left|\frac{Z_i(0)}{Y_i(0)}\right|.
 \tag{1}
\]

The normalized function already used in that proof is

\[
 f_i(z)=\frac{Z_i(z)}{U_iY_i(z)},\qquad
 L_i\le |f_i(0)|\le1.
 \tag{2}
\]

Exact conservation makes every \(Z_i\) a positive constant multiple of
the same original partition function. Dividing by the nonzero analytic
\(Y_i\) therefore preserves its zeros at every stop. The upper bounds
in (1) are hypotheses, not consequences of conservation.

[Runs.lean][runs], lines 122–135, concludes

\[
 \exists x\in[1/2,1]\quad
 \forall i:\quad
 U_iL_i^{21}\le
 \left|\frac{Z_i(x)}{Y_i(x)}\right|\le U_i.
 \tag{3}
\]

Its scalar nonvanishing assumption concerns \(Y_i\). It does not assert
that \(Z_i\) is zero-free in the disk, and it does not prescribe the
selected \(x\). The original supersymmetric Ward root is a separate
condition on the same physical mass and complete signed source ratios.

## 2. A fixed-root theorem from the donor's existing Harnack lemma

Let \(x_*\) be the already specified physical Ward root expressed in this
same analytic mass coordinate, and suppose \(|x_*|\le1\). In addition to
(1), assume

\[
 \frac{Z_i(z)}{Y_i(z)}\ne0
 \qquad\hbox{for every } |z|\le\frac32 .
 \tag{4}
\]

The donor's exact conservation means that proving (4) for the common
original partition is sufficient for all stops. Real-axis positivity
alone does not prove (4).

The disk radii in [Disk.lean][disk], lines 20–22, are exactly \(2\) and
\(3/2\). [Interior.lean][interior], lines 26–49, proves the following
inequality for every analytic \(f_i\) satisfying (2) and (4):

\[
 |f_i(0)|^5\le |f_i(x_*)|.
 \tag{5}
\]

Here is the complete numerical constant in the argument. The donor's
real harmonic function \(q(z)=-\log|f_i(z)|\) is nonnegative on
\(|z|\le3/2\). The Poisson kernel on that circle satisfies

\[
 \frac{(3/2)^2-|x_*|^2}
      {|(3/2)e^{\mathrm i t}-x_*|^2}
 \le
 \frac{3/2+|x_*|}{3/2-|x_*|}
 \le
 \frac{3/2+1}{3/2-1}=5.
\]

The Poisson and mean-value identities give

\[
 q(x_*)\le
 5\,\frac1{2\pi}\int_0^{2\pi}q((3/2)e^{\mathrm i t})\,dt
 =5q(0).
\]

Exponentiation yields (5). Thus the exact fixed-root pressure bound is

\[
 \boxed{
 U_iL_i^5
 \le
 \left|\frac{Z_i(x_*)}{Y_i(x_*)}\right|
 \le U_i .
 }
 \tag{6}
\]

No alternate mass is selected. The extra premise is nonvanishing of
the actual partition on the stated complex core. No cutoff-uniform
zero-free domain, original Ward root, or compatible analytic mass chart
has been established here.

## 3. Strict real positivity does not supply the missing complex premise

This is a scalar analytic test of the implication, not a gauge-theory
counterexample. For any \(0<\varepsilon\le1/2\), take the same function
at every stop and constant scalar factors:

\[
 Z_i(z)=f_i(z)=\frac{(z-3/4)^2+\varepsilon}{9},
 \qquad
 Y_i(z)=U_i=1,\qquad L_i=\frac1{16}.
 \tag{7}
\]

All stop-to-stop ratios are one. These entire functions satisfy the
abstract simultaneous-selector hypotheses. For every \(|z|\le2\),

\[
 |f_i(z)|
 \le \frac{(|z|+3/4)^2+\varepsilon}{9}
 \le \frac{121/16+1/2}{9}
 =\frac{129}{144}
 =\frac{43}{48}<1.
 \tag{8}
\]

At the normalization center,

\[
 f_i(0)=\frac1{16}+\frac{\varepsilon}{9},
 \qquad
 \frac1{16}<f_i(0)\le\frac{17}{144}<\frac18 .
 \tag{9}
\]

For every real \(x\), \(f_i(x)>0\). Nevertheless a separately prescribed
condition \(x-3/4=0\) fixes \(x_*=3/4\), where

\[
 f_i(x_*)=\frac{\varepsilon}{9}.
 \tag{10}
\]

For example, set \(\varepsilon=2^{-84}\). Equations (8)–(9) continue to
hold with the same \(U_i,L_i\), while

\[
 f_i(3/4)=\frac1{9\cdot2^{84}}
 <\frac1{2^{84}}
 =L_i^{21}
 <L_i^5=\frac1{2^{20}}.
 \tag{11}
\]

The existential selector remains valid at \(x=1/2\):

\[
 f_i(1/2)=\frac1{144}+\frac{\varepsilon}{9}
 \ge\frac1{144}
 >\frac1{256}=2^{-8}
 >2^{-63}
 >f_i(0)^{21}.
 \tag{12}
\]

The missing premise is visible exactly. The two complex zeros are

\[
 z=\frac34+\mathrm i\sqrt{\varepsilon},
 \qquad
 z=\frac34-\mathrm i\sqrt{\varepsilon},
 \qquad
 |z|^2=\frac9{16}+\varepsilon
 \le\frac{17}{16}<\frac94.
 \tag{13}
\]

They lie inside the radius-\(3/2\) core. Neither real positivity nor a
lower value at the center forbids them. Allowing \(\varepsilon\downarrow0\)
keeps the bounds in (8)–(9) fixed and sends the value at the prescribed
root to zero.

## 4. The complete-source consequence, with its extra hypotheses

The useful density criterion is stronger than the partition upper bound
in (1). At the same root and stop, require

\[
 \int
 \left\|\frac{\operatorname{density}_i(U;x_*)}{Y_i(x_*)}\right\|
 \,dU\le U_i.
 \tag{14}
\]

Here \(dU\) is the original normalized compact gauge Haar measure, and
the norm is the donor's full Grassmann coefficient norm, with the
specified transported source radii. The density and the signed partition
must be those of the same actual history. Equation (14) cannot be
replaced by an upper bound on the absolute value of the integrated
partition.

Use the donor's \(X_i\) for its complete normalized density. The exact
normalization identity [Pixels.lean][pixels], lines 46–51, gives

\[
 \operatorname{Stated}(X_i)
 =
 \int
 \left\|
 \frac{\operatorname{density}_i(U;x_*)}{Z_i(x_*)}
 \right\|\,dU
 =
 \frac{\displaystyle
       \int\left\|\operatorname{density}_i(U;x_*)/Y_i(x_*)\right\|\,dU}
      {\left|Z_i(x_*)/Y_i(x_*)\right|}
 \le L_i^{-5}.
 \tag{15}
\]

This calculation retains the signed denominator. Multiplying both
density and partition by a common scalar leaves (15) unchanged.

Suppose the lower budget has a coarse-volume bound, with the donor's
real \(A\ge0\) and coarse side \(c\),

\[
 L_i\ge \exp(-A\,c.\operatorname{val}^{\,4}).
 \tag{16}
\]

Then

\[
 \operatorname{Stated}(X_i)
 \le \exp(5A\,c.\operatorname{val}^{\,4})
 =\operatorname{Globe.expo}(-5A,c).
 \tag{17}
\]

[Norm.lean][norm], lines 15–25, additionally requires continuity,
\(\operatorname{Cvol}(X_i)=1\), even \(c.\operatorname{val}\ge4\), and
\(\operatorname{Healing}(J,X_i)\). The latter is defined in
[Patron.lean][patron], lines 24–25: positivity of the original reflected
functional for every adapted link cut and every bounded gauge-neutral
Grassmann test supported beyond its stated margin. It imposes no
even-grading restriction on the test. Its propagation at an actual
blocking step is the theorem at lines 26–28.

For a local test with the donor's support condition
\(\operatorname{Fence}(\operatorname{square}(p,r),x)\), full coefficient
bound \(\operatorname{WithinP}(w,x)\), and

\[
 r+2\operatorname{longM}(J)\le c.\operatorname{val},
 \qquad
 \operatorname{longM}(J)=40(J.J+3),
\]

the donor theorem and (17) imply

\[
 \boxed{
 |\operatorname{Tide.fresh}(X_i,x)|
 \le
 \exp\!\left(5A[2(r+2\operatorname{longM}(J))]^4\right)w .
 }
 \tag{18}
\]

The definition of this exact support cost is
[Fable.lean][fable], line 30.

For the donor's \(J.J=4\), this is exactly

\[
 \operatorname{longM}(J)=280,\qquad
 |\operatorname{Tide.fresh}(X_i,x)|
 \le \exp\!\left(5A(2r+1120)^4\right)w.
 \tag{19}
\]

The full four-direction reflection argument is essential to the donor's
volume cancellation. Original temporal reflection positivity alone
does not establish the required hypotheses under the original periodic
spatial and antiperiodic temporal seams. The actual Majorana analogue
of this source/reflection interface still has to be proved.

For a cutoff-uniform conclusion at a fixed retained scale, \(A\), the
support margin, the physical source radius and the source price \(w\)
must have the required cutoff-independent bounds. Fine-volume costs
in (16) do not give this conclusion. For a terminal C18 lower bound,
one also needs the real-positive canonical extracted partition and a
cutoff-independent positive lower bound for \(U_i\) in that specified
scalar convention: (6) is relative to \(U_i\).

## 5. Relation to PR268 and the next physical supplier

The inspected PR268 packet already contains:

- the six-flavor trace-neutral pressure polynomial and the absence of
  that cancellation for one Majorana field;
- exact common scalar compensation, which preserves physical ratios;
- conditional finite mass/stiffness shooting;
- complete signed Ward transport, including the distinction between a
  retained-coordinate root and the original physical Ward root.

These are in [MASS_BRIDGE.md][mass-bridge],
[majorana_single_mass_shooting.md][shooting], and
[su2_signed_Ward_transport.md][ward], at the pinned PR268 head.
Reproducing those finite identities would not supply (4), (14), or (16).

The next constructive supplier is now precise: on the actual original
Ward-tuned history, establish the same complex mass chart with (4), the
full-density upper budget (14), and the coarse-volume relative lower
budget (16), together with the full reflection/source interface.
Then (6) and (18) follow with the exact constants above.

A real-parameter alternative can avoid (4). If \(Z_i/Y_i>0\) on the
interval from \(0\) to the prescribed real \(x_*\), the exact identity is

\[
 \log\frac{Z_i(x_*)/Y_i(x_*)}{Z_i(0)/Y_i(0)}
 =
 \int_0^{x_*}
 \left(\frac{\partial_x Z_i(x)}{Z_i(x)}
              -\frac{\partial_xY_i(x)}{Y_i(x)}\right)\,dx.
 \tag{20}
\]

A uniform coarse-volume bound on the absolute value of this complete
mass response supplies a fixed-root pressure floor directly. Its first
term is the actual transported mass insertion divided by the signed
partition, with every kernel and source derivative included when the
history depends on mass. The [original bound][original-pressure]
\(0\le\partial_m\log Z_m\le6V/(1+m)\) pays the fine volume; the required
estimate prices the remainder after the specified scalar extraction.
Neither scalar compensation nor the donor's existential selection
proves that estimate.

An explicit sufficient real-axis corollary uses the same \(A\ge0\)
and coarse side \(c\). In addition to positivity on that real interval
and the center bound in (1), assume

\[
 \left|
 \int_0^{x_*}
 \left(\frac{\partial_xZ_i(x)}{Z_i(x)}
       -\frac{\partial_xY_i(x)}{Y_i(x)}\right)\,dx
 \right|
 \le A\,c.\operatorname{val}^{\,4},
 \qquad
 L_i\ge e^{-A\,c.\operatorname{val}^{\,4}},
 \tag{21}
\]
\[
 \int
 \left\|\frac{\operatorname{density}_i(U;x_*)}{Y_i(x_*)}\right\|
 \,dU\le U_i.
\]

Equation (20) then gives the real-positive lower bound

\[
 \frac{Z_i(x_*)}{Y_i(x_*)}
 \ge
 \frac{Z_i(0)}{Y_i(0)}e^{-A\,c.\operatorname{val}^{\,4}}
 \ge U_iL_i e^{-A\,c.\operatorname{val}^{\,4}}
 \ge U_i e^{-2A\,c.\operatorname{val}^{\,4}}.
 \tag{22}
\]

The exact full-density ratio in (15) consequently satisfies

\[
 \operatorname{Stated}(X_i)
 \le
 \frac{U_i}{U_i e^{-2A\,c.\operatorname{val}^{\,4}}}
 =
 e^{2A\,c.\operatorname{val}^{\,4}}
 =
 \operatorname{Globe.expo}(-2A,c).
 \tag{23}
\]

Under the unchanged continuity, normalization, \(\operatorname{Healing}\),
geometry, full-source and support hypotheses of Section 4, the donor
theorem therefore yields, at \(J.J=4\),

\[
 \boxed{
 |\operatorname{Tide.fresh}(X_i,x)|
 \le e^{2A(2r+1120)^4}w .
 }
 \tag{24}
\]

Both the complete mass-response estimate (21) and the full-density
upper estimate remain unsupplied conditions on the actual Ward-tuned
history. The real-axis corollary does not assume complex nonvanishing,
and does not establish either of these physical estimates.

The present note establishes only the conditional calculation and the
analytic quantifier test. No all-scale interacting inequality, Ward
trajectory, continuum limit, or score increment follows without the
named physical suppliers.

## Source receipt

Eight exact donor files and their Git blob identifiers are recorded in
the adjacent [pressure_source_manifest.json](pressure_source_manifest.json).
The source review is not
a new Lean build. Equations (8)–(13) are elementary exact calculations;
no numerical approximation or lattice surrogate is used.

[runs]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Runs.lean
[disk]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Disk.lean
[interior]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Interior.lean
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean
[pixels]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Pixels.lean
[patron]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Tide/Patron.lean
[fable]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Plum/Fable.lean
[original-pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md
[mass-bridge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91029a50c1e261704ebd449d13e6248931695687/n1/research/openai_november_reproduction_20261201/qcd/MASS_BRIDGE.md
[shooting]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91029a50c1e261704ebd449d13e6248931695687/n1/research/openai_november_reproduction_20261201/finite_interfaces/majorana_single_mass_shooting.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91029a50c1e261704ebd449d13e6248931695687/n1/research/openai_november_reproduction_20261201/ward_mass/su2_signed_Ward_transport.md
