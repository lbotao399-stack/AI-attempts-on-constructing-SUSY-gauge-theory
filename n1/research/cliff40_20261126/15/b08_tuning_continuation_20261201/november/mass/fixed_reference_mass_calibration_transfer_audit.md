# November mass calibration: exact fit, admissible zero coordinate, and the physical gap

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/endpoint_structure`.
Issue149, original Wilson–Majorana B08.3.
This follows the research-priority instruction at main commit
`c926bd73b20bfa10a629bcedb10db691760f4741`.

The November shooting theorem permits a zero **internal mass coordinate**.
The subsequent physical mass theorem uses a strictly positive, separated
reference margin and a controlled correction between that coordinate and
the calibrated current. The zero coordinate therefore remains a concrete
adaptation opportunity; neither its physical identification nor an
original SYM critical mass follows from the imported theorem.

This note reproduces the original six-flavor mass calculation, identifies
the exact correction and normalization obligations, and tests their
scope against B08. No field, source, four-spinor output, clover, contact,
thermal arc, or independent history of the original SYM problem is
changed. New completion credit is zero.

## 1. Immutable sources and the three distinct mass statements

The formal source is `yang-mills-group/OpenAI-QCD-20261104`
at commit `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`,
tree `17e75e38a02f196594bceb32a9c7cdd7a10f4df6`.
The supplementary review is `yang-mills-group/QCD`
at commit `9b2971888b9d525431bdb398ae2cb3ac33bf28e5`,
tree `23591882db93937d65e150b37af2a2dc0580d71a`.
Every input's original path, commit, Git blob, byte length, and SHA256
are recorded in `inputs/retrieved_pins.json`.
The external source bodies are not redistributed in this packet.

All formal paths in the following table begin with `proof/YM/`.
The listed line numbers refer to the immutable source bytes, not an
edited local version.

| Exact source | Declaration and scope |
|---|---|
| `Massive/Tuner/Shoot.lean:43–64` | `Reference.Gated` and `Reference.tune`: a full QCD history whose terminal shooting coordinate is prescribed. |
| `Massive/Jasper/Source.lean:33–37` | `Sequence.Service`: six positive, separated limits of the actual blocked-density mass readings. |
| `Massive/Target/Tower.lean:165–181` | `Run.massRead`: a quadratic coefficient of the actual density at flat links, with the specified plane and per-site/per-fiber normalization. It is not the physical mass definition. |
| `Massive/Target/Physics.lean:59–119` | `Signals.Read`, `Masses`, and `Pair`: physical divergence coefficients, their least-squares fit, and the later density normalization. |
| `Affina/Fit.lean:23–44` | `charter` and `elementsP`: the positive fitted masses follow from `Service` and actual Ward-coefficient error bounds. |
| `Affina/Pearls.lean:38–62` | `backs` proves the unrescaled divergence identities; `destiny` then obtains the normalized identities using nonzero mass sums and differences. |
| `Massive/PCAC/Sum.lean:45–71` | `passport` and `charge` retain the full blocking correction in the axial mass sum. |
| `MassiveCompletion/PCACReadout.lean:63–124` | The relative-defect and accumulated-defect theorems require the actual nonzero denominators and errors relative to those same denominators. |

Thus the source distinguishes the shooting coordinate, the blocked
quadratic reading, and the physical Ward coefficient. The published
supplement reports successful finite contact checks and an unverified
continuum normalization comparison. That is not a demonstrated flaw
in the QCD construction.

## 2. Reproduce the complete six-flavor mass fit

Use the original source notation: `u` is the six reference-scale
mass readings, `b` is the symmetric axial divergence coefficient,
and `tau` is their positive common margin. The two orientations
of every unequal flavor pair are included, giving thirty terms.
`bMass` denotes the fitted mass in `Signals`.
The original definitions give, for every one of the six flavors,

\[
\begin{aligned}
\operatorname{loss}(b,u)
 &=\sum_{i=0}^{5}\ \sum_{\substack{j=0\\j\ne i}}^{5}
       (b_{ij}-u_i-u_j)^2,\\
\operatorname{bMass}_i
 &=\frac14\left[
       \sum_{j\ne i}b_{ij}
       -\frac1{10}\sum_{k=0}^{5}\sum_{j\ne k}b_{kj}
    \right].
\end{aligned}
\tag{1}
\]

The normal equations and their summed equation are

\[
4\operatorname{bMass}_i+\sum_{k=0}^{5}\operatorname{bMass}_k
   =\sum_{j\ne i}b_{ij},
\qquad
10\sum_{k=0}^{5}\operatorname{bMass}_k
   =\sum_{k=0}^{5}\sum_{j\ne k}b_{kj}.
\tag{2}
\]

For the arbitrary six-component perturbation `p` already used
in `SixFit.Squares.exact_fit`, every linear term cancels:

\[
\begin{aligned}
&\operatorname{loss}(b,\operatorname{bMass}+p)
       -\operatorname{loss}(b,\operatorname{bMass})\\
&\qquad=\sum_{i=0}^{5}\sum_{j\ne i}(p_i+p_j)^2
 =8\sum_{i=0}^{5}p_i^2+2\left(\sum_{i=0}^{5}p_i\right)^2.
\end{aligned}
\tag{3}
\]

The right side is strictly positive unless all six entries of `p`
vanish. This proves both minimization and uniqueness, without dropping
either orientation of any channel.

For one fitted mass, the coefficient of each incident unordered
axial pair in (1) is `1/5`; the coefficient of each of the
ten nonincident pairs is `-1/20`. Consequently

\[
5\frac15+10\frac1{20}=\frac32.
\tag{4}
\]

For a fixed unequal pair, the complete coefficient accounting is:

| Axial pair in (1) | Number | Fitted sum | Axial residual | Fitted difference |
|---|---:|---:|---:|---:|
| The pair `(i,j)` | 1 | `2/5` | `3/5` | `0` |
| `i` with a third flavor | 4 | `3/20` | `-3/20` | `1/4` |
| `j` with a third flavor | 4 | `3/20` | `-3/20` | `-1/4` |
| Neither `i` nor `j` | 6 | `-1/10` | `1/10` | `0` |

Here “axial residual” means
`b_ij-bMass_i-bMass_j`. Using the original exact exchange
symmetry merely identifies equal coefficients from the thirty-term
sum; it imposes no new condition on any physical field.
The absolute coefficient sums are exactly

\[
\frac25+8\frac3{20}+6\frac1{10}=\frac{11}{5},
\quad
\frac35+8\frac3{20}+6\frac1{10}=\frac{12}{5},
\quad
8\frac14=2.
\tag{5}
\]

The source assumes, on the same common calibrated construction,

\[
\tau>0,\qquad u_i\ge\tau,\qquad
|u_i-u_j|\ge\tau,\qquad
|b_{ij}-u_i-u_j|\le\frac{\tau}{100}.
\tag{6}
\]

Equation (4) gives

\[
|\operatorname{bMass}_i-u_i|
 \le\frac{3\tau}{200},
\qquad
\operatorname{bMass}_i\ge\frac{197\tau}{200}>0.
\tag{7}
\]

For distinct flavors, positivity and separation imply
`u_i+u_j>=3 tau`: the smaller is at least `tau`,
and the larger exceeds the smaller by at least `tau`.
Equations (5) therefore give the exact denominator and residual bounds

\[
\begin{aligned}
\operatorname{bMass}_i+\operatorname{bMass}_j
 &\ge 3\tau-\frac{11\tau}{500}
   =\frac{1489\tau}{500},\\
|b_{ij}-\operatorname{bMass}_i-\operatorname{bMass}_j|
 &\le\frac{12\tau}{500},\\
|\operatorname{bMass}_i-\operatorname{bMass}_j|
 &\ge\tau-\frac{2\tau}{100}
   =\frac{49\tau}{50}.
\end{aligned}
\tag{8}
\]

The original vector coefficient is `s.polar i j`; its
error from `u_i-u_j` is also at most `tau/100`.
Thus its error from the fitted difference is at most
`3 tau/100`. The two density factors in
`Signals.renP` and `Signals.renS` obey

\[
\left|
\frac{b_{ij}}{\operatorname{bMass}_i+\operatorname{bMass}_j}-1
\right|\le\frac{12}{1489},
\qquad
\left|
\frac{\operatorname{polar}_{ij}}
     {\operatorname{bMass}_i-\operatorname{bMass}_j}-1
\right|\le\frac3{98}.
\tag{9}
\]

These reproduce the supplementary audit's rational bounds. They do
not compare the calibrated currents with a separately prescribed
physical current, and do not identify their fitted mass with the
original SYM Ward ratio.

Setting `tau=0` does not specialize (6): it contradicts its
strict first hypothesis. A new sequence of positive margins tending
to zero would require simultaneous control of the histories, source
normalization, and relative errors on that sequence. Those statements
are not consequences of (1)–(9).

## 3. The zero shooting coordinate is allowed; its full correction remains

`Massive.Shooting.fiber` takes a continuous map of the square
that preserves each boundary coordinate on its corresponding face.
For every target with absolute value less than one it produces a
preimage on the vertical median. Its hypotheses include the target
zero.

In `Reference.tune`, this produces the exact terminal condition

\[
U\,n=\operatorname{rangeG}(J,n,n,\kappa,r,x)\,\theta_c.
\tag{10}
\]

Hence `theta_c=0` gives `U n=0`. This conclusion is
not restricted to positive target coordinates. Its input, however,
is the verified QCD shooting history and its face conditions;
no such original SYM history or face comparison is imported by
changing the target value.

More precisely, `PCAC.Sum.passport` transports the two original
marked densities through the same full blocking history. Each
orientation acquires the same `passenger` correction. Subtraction
cancels it; addition doubles it. Using the source's `chord`
readout and the recursively transported `Deck` object `M`,
`PCAC.Sum.charge` states the following identities.
Its `S`, `R`, `A`, `X`, and `Y`
are the original scheme, period, complete run, and mutually inverse
spinor matrices. Every one of these arguments is retained below.

\[
\begin{aligned}
&\operatorname{chord}\bigl(Y,a,b,A,i,
  \operatorname{toStop}(S,R,A.\beta,A.w,q,i,
                 \operatorname{vectorDiff}(a,b,X,A,q))\bigr)\\
 &=\operatorname{massRead}(A,i,a)-\operatorname{massRead}(A,i,b),\\
&\operatorname{chord}\bigl(Y,a,b,A,i,
  \operatorname{toStop}(S,R,A.\beta,A.w,q,i,
                 \operatorname{axialSum}(a,b,X,A,q))\bigr)\\
 &=\operatorname{massRead}(A,i,a)+\operatorname{massRead}(A,i,b)
       -2\operatorname{chord}(Y,a,b,A,i,\operatorname{passenger}(M_i)),\\
M_q&=0,\qquad
M_i=\operatorname{liftM}(A,X,a,b,i,M_{i+1})\quad(i<q).
\end{aligned}
\tag{11}
\]

Both lines retain the same actual density and normalization.
Equation (11) records the QCD
theorem; it defines no new SYM insertion.

If both blocked mass readings vanish, the second line is still
`-2 chord(Y,a,b,A,i,passenger(M_i))`. No algebra in the zero-target
shooting theorem makes this correction vanish.
`Portland.Border.pricedB` retains its complete path, source,
matrix-inverse, and calibration hypotheses. Its additional budget is
`Cr<=r*tauV/2`, with `r>0` and `tauV>0`.
The source proof sets `V=r*tauV`; for the flavor `w`
selected by the original Boolean orientation it sets
`v=(C.A i).massRead 0 w`,
`z=s0 w`, and
`g=chord U' a b (C.A i) 0 (passenger (M 0))`.
Here `C` is the same constructed sequence, and `s0`
is its reference-scale mass limit. Its two separate estimates are

\[
\begin{aligned}
V&=r\tau_V>0,\\
\|v-z\|&\le V/2\quad\hbox{eventually on the same sequence},\\
\|g\|&\le\mathrm{Cr}\le r\tau_V/2,\\
\|v-g-z\|
&\le\|v-z\|+\|g\|
\le V/2+r\tau_V/2=r\tau_V.
\end{aligned}
\tag{11a}
\]

The last expression is the actual transported-reading discrepancy
in its `costB` conclusion. The first half-budget comes from
convergence of the mass reading; the second comes from the full
passenger estimate. Neither is removed by the zero-coordinate
shooting identity. `Affina.Pearls.backs` then proves the unrescaled
continuum identities; `destiny` performs the later density
rescalings only after positive, distinct fitted masses are available.

The concrete adaptation target is therefore the full zero-target
history **together with** the actual correction estimate and physical
current matching. Replacing the physical Ward mass by `U n`
would remove precisely the term displayed in (11).

## 4. Signed normalization is a separate, verified requirement

`Massive.Finite.Core` defines the unnormalized gauge–Berezin
functional and its actual partition before dividing by it. For even
period `n>=4` and nonnegative `beta`,
with `F` Dirac flavors of bare masses `m_i`,
`Massive.Checker.lower` proves

\[
Z_{\rm QCD}\ge
Z_{\rm gauge}\prod_{i=0}^{F-1}(4+m_i)^{12n^4}.
\tag{12}
\]

The proof retains the original signed density. It uses the full
site-saturation insertions, exact Berezin order, reflection
inequality, and both checkerboard colors. It does not assume a
nonnegative marginal at each gauge field or pair equal masses.
The strict result excludes the special onsite value `m_i=-4`.

This is a QCD regulator theorem. Its own statement distinguishes
normalization at the starting cutoff from pressure estimates after
blocking and scalar extraction. Correspondingly,
`Run.Actual.normal` requires the actual joint integral to be
strictly positive at **every** active level. Formula (12) alone
does not prove that requirement for a new Majorana history.

Even a proved normalizing partition floor does not provide the
original Ward determinant. Keeping the original hatted raw source
coefficients and both independent gauge integrations gives exactly

\[
\frac{
 (\widehat s_2/Z_N)(\widehat\tau_1/Z_N)
 -(\widehat s_1/Z_N)(\widehat\tau_2/Z_N)}
 {(\widehat c_1/Z_N)(\widehat\tau_2/Z_N)
 -(\widehat c_2/Z_N)(\widehat\tau_1/Z_N)}
=\frac{P_N}{\widehat\delta_N},
\quad Z_N\ne0,\quad\widehat\delta_N\ne0.
\tag{13}
\]

Thus the new complete partition comparison in this packet removes a
normalization obstruction but does not force a zero or a small value
of the original quotient. No independent uniform lower bound on
`widehat delta_N` is added to B08: nonvanishing on the
chosen original sequence and the required relative residual suffice.

## 5. Exact remaining transfer requirements for the original B08 family

| Imported November assertion | What must still be proved for the original SYM construction |
|---|---|
| Six fundamental Dirac flavors, with all thirty unequal-flavor readings | A derivation for the original single adjoint Majorana field and its complete supercurrent source. The off-diagonal one-flavor loss has no terms and cannot supply the six-flavor uniqueness argument. No flavor copies are added here. |
| A chosen sequence of even physical periods and RG depths | The original quantifiers `3|N`, `N>=36`, including odd admitted cutoffs; eventual residual control and the inherited regular finite-prefix selection must refer to the same original family. |
| Sufficiently large fixed reference coupling with its calibrated running history | The declared original `g_N^2=1/log N`, `beta_N=4 log N`, with no retuning of the family. |
| Zero internal shooting coordinate from (10) | Actual cap masses `|m_N|<=1/2592` and the complete original residual `N|P_N/widehat delta_N|`; (11) cannot be discarded. |
| Algebraic convergence from accumulated relative defects | Primitive estimates for the actual complete source, all generated insertions and contacts, with the same signed normalization and original independent histories. |

The exact scalar division step in
`PCACReadout.relative_ratio` is regulator independent:
division by a nonzero physical denominator converts a residual bound
in units of that denominator into the corresponding quotient bound.
Its accumulated version also needs the identity identifying the final
defect with the actual measured correlators. It supplies neither the
denominator's nonvanishing nor the primitive estimates. Applying only
that algebra to B08 therefore leaves the substantive target unchanged:

\[
|m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{14}
\]

The source's two conditional fit-limit theorems themselves allow an
arbitrary reference `Mass`, including all six reference masses
equal to zero. Positivity and separation enter
`positive_injective` and the later physical target, not those
conditional convergence statements. An admissible zero-mass limit
therefore remains available **if** the actual nonzero-denominator and
relative primitive-defect hypotheses can be proved on its common
sequence.

## 6. Verification and attribution

`verify_fixed_reference_mass_calibration.py` has one primary
exact arithmetic group. It retains all six masses and all thirty
ordered flavor channels, verifies the normal equations and complete
loss identity, checks every pair's rational coefficient sums, and
reproduces both constants in (9). It also verifies the scalar
normalization cancellation (13). The empty one-flavor off-diagonal
design is recorded only as the exact scope boundary of the imported
fit, not as a modification or simulation of SYM.

The checker binds the fourteen-source registry; the aggregate replay
checks the external bytes in separately pinned immutable checkouts.
The submitted Lean build is not rerun here. No interacting gauge
integral or original physical numerator is computed by this
arithmetic replay.

The fitted-mass formula, shooting theorem, corrected Ward transport,
QCD partition lower bound, and the two rescaling constants are all
attributed to the pinned November sources. Their reproduction earns
no new SYM completion credit. The original score remains
`1012/25=40.48`; the requested `203/5=40.60`
requires the still unproved physical condition (14).
