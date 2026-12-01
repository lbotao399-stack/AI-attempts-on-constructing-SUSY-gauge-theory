# An explicit positive endpoint for the complete original numerator

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root`.
Independent constant and executable audit: `/root/endpoint_structure`.
Distinct mathematical and criterion review: `/root/acceptance_new`.
Issue 149, cliff40-15, original Wilson–Majorana B08.3.4, PR239.
Input: `38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.

This theorem gives an explicit integer upper mass and strict original
numerator and determinant margins at every cutoff of the fixed running
family. Its inputs include the already proved highest mass coefficients;
those coefficients are inherited and receive no separate credit here.
The proof bounds every remaining coefficient of the complete physical
polynomials. The resulting common auxiliary search interval is larger
than the original critical-mass cap. That cap remains mandatory for
the eventual critical or controlled-residual witness; no such witness
is established by a positive endpoint alone.

## 1. Common construction data and the actual endpoint

For both pending sign sides declare the same original theta-zero,
unfluxed Wilson–Majorana family:

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
g_N^2=\frac1{\log N},\quad\beta_N=4\log N.
\tag{1}
\]

The fixed running constant is one. No separately prescribed physical
output coupling is added to this family. Both products below are the
original independently integrated products:

\[
P_N=\widehat s_2\widehat\tau_1-
       \widehat s_1\widehat\tau_2,
\qquad
\widehat\delta_N=\widehat c_1\widehat\tau_2-
       \widehat c_2\widehat\tau_1.
\tag{2}
\]

Hats retain exactly the original unnormalized amplitudes, so
\(P_N/Z_N^2=s_2\tau_1-s_1\tau_2\) and
\(\widehat\delta_N/Z_N^2=c_1\tau_2-c_2\tau_1\).
The original probe, full four-spinor readouts, clover leaves, temporal
seam and both independent integrations are unchanged.

The declared two sides and their common auxiliary search interval are

\[
\boxed{\begin{aligned}
m_N^-&=-\frac1{2592},\\
m_N^+&=1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3},\\
&\hspace{5mm}[m_N^-,m_N^+].
\end{aligned}}
\tag{3}
\]

Every exponent in (3) is a positive integer. Thus \(m_N^+\) is an
explicit integer greater than one. The theorem proves

\[
\boxed{\begin{aligned}
P_N(m_N^+)
&\ge\frac{288\,(m_N^+)^{12N^4-2N/3-1}}
 {N^{192N^4}(416\log N)^{4N/3}}>0,\\
\widehat\delta_N(m_N^+)
&\ge\frac{288\,(m_N^+)^{12N^4-2N/3-2}}
 {N^{192N^4}(416\log N)^{4N/3}}>0.
\end{aligned}}
\tag{4}
\]

The same two bounds hold at every real \(m\ge m_N^+\), with
that \(m\) in their numerator powers. In particular the original
quotient is regular and positive at the upper side. No sign at
\(m_N^-\), critical zero, or small physical residual is asserted.

The common [construction manifest](../construction_manifest.json)
declares (1)–(3) for both B08.3.3 and B08.3.4. The original critical
and residual witnesses in B08.3.5 must still lie in
\([-1/2592,1/2592]\), with the original required limit
\(N|P_N/\widehat\delta_N|\to0\). The wider auxiliary interval
does not discharge that requirement or extend cap-only estimates.

## 2. Inherited complete-polynomial coefficients

The original \(12N^4\)-position Majorana integral has oriented
vacuum Pfaffian of degree \(6N^4\). Its two-fermion coefficients
are full Pfaffian minors. Consequently the original quantities in
(2) are finite polynomials in the bare mass, even on Dirac kernel
strata. The real coherent adjunction makes every coefficient real.

The frozen [complete numerator calibration][numerator], equations
(3), (13), and (18), and the accepted [determinant anchor][determinant],
equations (3)–(4), prove at every \(\beta\ge4\):

\[
\begin{aligned}
\deg_mP_N&=12N^4-2t,\\
[m^{12N^4-2t}]P_N
&\ge\frac{288e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}}>0,\\
\deg_m\widehat\delta_N&=12N^4-2t-1,\\
[m^{12N^4-2t-1}]\widehat\delta_N
&\ge\frac{3072e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}}>0.
\end{aligned}
\tag{5}
\]

The square brackets mean the coefficient of the displayed power.
These exact inherited results retain the entire temporal hopping
matrix and full compact gauge integral. Their coefficients are
\(-2B(t-1)E(t-1)\) and \(-4B(t)E(t-1)\) in that source's
notation, where \(B(s)>0\) and \(E(s)<0\). No relabeling of
those static coefficients is a new physical result.

At the coupling in (1), the common smaller lower bound in (5) is

\[
\frac{288}{N^{192N^4}(416\log N)^{4N/3}},
\tag{6}
\]

because \(e^{48\beta_NN^4}=N^{192N^4}\),
\(10816=(104)^2\), and \(\beta_N=4\log N\).
The new task is to dominate all lower coefficients at one actual,
declared mass. A positive highest coefficient alone is not a sign
at any previously selected finite mass.

## 3. Complete complex-mass bounds with the original source normalization

For this analytic coefficient estimate only, put the original bare
mass on the complex circle \(|m|=16\); gauge links remain on their
original real compact group. The four original one-axis hopping
operators each have norm one. Their full Wilson spin factors commute
with the unitary color shifts, and multiplying the complete operator
by its adjoint, using \(\gamma_\mu^2=I\), gives the identity.
The antiperiodic temporal seam remains in that unitary shift. Hence

\[
\|D_W(0)\|\le8,\qquad
\|D_W(m)^{-1}\|\le\frac18,\qquad
\|D_W(m)\|\le24\quad (|m|=16).
\tag{7}
\]

The inverse in (7) is used only on the invertible auxiliary complex
circle to bound coefficients of the original finite polynomials.
No physical quotient is evaluated on that circle and no inverse at
a singular physical mass is used. The unitary charge-conjugation
normalization gives

\[
\left|\frac{\operatorname{Pf}(CD_W(m))}
 {\operatorname{Pf}(C)}\right|\le24^{6N^4}.
\tag{8}
\]

Each original four-leaf clover satisfies \(\|F_{\mu\nu}\|\le1\),
since each of its eight signed unitary coefficients has absolute
weight \(1/8\). With generators \(-i\sigma_a/2\), this means
\(\sum_a(F_{\mu\nu}^a)^2\le4\). The trace of the adjoint of
one bivector Clifford matrix times another is four when the planes
are equal and zero otherwise. Thus the full coefficient row of
\(\chi(x)\), from all color and spinor inputs to all four outputs,
has squared Hilbert–Schmidt norm bounded by

\[
4\sum_{\mu<\nu,a}(F_{\mu\nu}^a(x))^2\le96.
\tag{9}
\]

The same bound holds for \(S_0(x)\), whose extra \(\gamma_0\)
acts unitarily on its complete input. The three-plane row of
\(T_0(x)\) has squared bound \(48\), so \(96\) is a common bound.

The probe is originally at one spatial origin. After complete
integration, spatial translation invariance rewrites its pairing
with a full sheet exactly as \(1/N^3\) times the pairing of two
full sheet sums. This identity also holds at complex mass; it is
not asserted at a fixed gauge configuration. Each summed source
row then has squared norm at most \(96N^3\), since inputs at
distinct sites occupy distinct columns. Apply Hilbert–Schmidt
Cauchy to the entire averaged-source integrand. Equations (7)–(9)
bound either complete readout by

\[
\frac1{N^3}(96N^3)\frac18\,24^{6N^4}
=12\cdot24^{6N^4}.
\tag{10}
\]

Both original readout matrices are unitary and add no spinor
multiplicity to (10). The product Haar measure is normalized and
the original real Wilson weight is at most one, so (10) remains
valid after the complete gauge integration.

Spatial divergences sum to zero by the original periodic boundary
condition. Each temporal centered difference is half the difference
of two complete sheet amplitudes, each bounded by (10). Therefore
(10) bounds every \(\widehat c_i,\widehat s_i,\widehat\tau_i\)
on that circle, including the full current divergence. The products
of their independently integrated amplitudes in (2) obey

\[
\boxed{
|P_N(m)|,\ |\widehat\delta_N(m)|
\le288\cdot24^{12N^4},\qquad |m|=16.
}
\tag{11}
\]

Every thermal image, spatial path, full Pfaffian minor, and gauge
region remains in this estimate.

## 4. Every lower coefficient and the positive margin

Cauchy's formula proves for each integer \(k\ge0\)

\[
|[m^k]P_N|,\ |[m^k]\widehat\delta_N|
\le\frac{288\cdot24^{12N^4}}{16^k}.
\tag{12}
\]

For either polynomial, the sum of the absolute values of all lower
coefficients is therefore strictly less than

\[
288\cdot24^{12N^4}\sum_{k=0}^{\infty}16^{-k}
=\frac{1536}{5}\,24^{12N^4}
<512\cdot24^{12N^4}.
\tag{13}
\]

This geometric series only bounds a finite coefficient sum. It
does not replace the physical law by a hopping approximation.
Every term of the actual finite polynomials is included.

Because \(\log N<N\), (3) and (6) give the exact calculation

\[
\begin{aligned}
&\frac{288}{N^{192N^4}(416\log N)^{4N/3}}
 (m_N^+-1)\\
&\quad=576\cdot24^{12N^4}
 \left(\frac N{\log N}\right)^{4N/3}
>512\cdot24^{12N^4}.
\end{aligned}
\tag{14}
\]

At a mass at least one, every lower power is at most the
next-to-leading power. For the complete numerator this yields

\[
\begin{aligned}
P_N(m_N^+)
&\ge(m_N^+)^{12N^4-2t-1}
 \left[
 \frac{288m_N^+}{N^{192N^4}(416\log N)^{4N/3}}
 -512\cdot24^{12N^4}\right]\\
&\ge\frac{288(m_N^+)^{12N^4-2t-1}}
 {N^{192N^4}(416\log N)^{4N/3}}>0.
\end{aligned}
\tag{15}
\]

The determinant has degree one less and a larger positive leading
coefficient, so the identical estimate with that degree gives its
second bound in (4). Both arguments hold for every \(m\ge m_N^+\).

At the first required cutoff the endpoint is exactly

\[
\boxed{m_{36}^+=1+2^{705439057}3^{665128032}13^{48}.}
\tag{16}
\]

Here \(36^4=1679616\), \(24=2^3\cdot3\),
\(36=2^2\cdot3^2\), and
\(416\cdot36=2^7\cdot3^2\cdot13\).
This large integer is a finite existence supplier, not an estimate
of the critical mass.

## 5. Verified common interval and normalized physical margins

All masses in (3)'s interval are greater than minus one. Therefore
\(0<\kappa=1/[2(m+4)]<1/6\). The inherited
[signed partition theorem][partition], equations (1)–(2), already
holds on this entire domain:

\[
\boxed{
Z_N(m,\beta_N)\ge
\left[\frac{(1+m)^6}{576^4 e^3\beta_N^6}\right]^{N^4}>0.
}
\tag{17}
\]

The full original signed law is retained. Its normalized source
amplitudes are real continuous functions on the common interval,
since their numerators are polynomials and (17) holds. No
small-cap source estimate is extended, and no interior determinant
zero is excluded by this continuity assertion.

For positive real mass, the same complete hopping norm argument
as in (7) gives \(\|D_W(m)\|\le m+8\). Thus

\[
0<Z_N(m,\beta_N)\le(m+8)^{6N^4}.
\tag{18}
\]

The strict margins in the original normalized physical products are

\[
\boxed{\begin{aligned}
\frac{P_N(m_N^+)}{Z_N(m_N^+)^2}
&\ge\frac{288(m_N^+)^{12N^4-2N/3-1}}
 {N^{192N^4}(416\log N)^{4N/3}(m_N^++8)^{12N^4}}>0,\\
\frac{\widehat\delta_N(m_N^+)}{Z_N(m_N^+)^2}
&\ge\frac{288(m_N^+)^{12N^4-2N/3-2}}
 {N^{192N^4}(416\log N)^{4N/3}(m_N^++8)^{12N^4}}>0.
\end{aligned}}
\tag{19}
\]

Equations (3), (4), (17), and (19) cover every required cutoff,
including the finite prefix, at the same fixed running coupling.
No physical integral evaluation or separate choice of running
constant is needed to select the explicit endpoint.

## 6. Attribution, scope and verification

Inherited: full polynomiality and degrees, positive highest
coefficients and their floors, original signed normalization,
and the unchanged Ward prescription. New composition: the complete
complex-mass source and coefficient bounds (10)–(13), the explicit
integer endpoint (3), and strict original margins (4), (19), on
one declared common family. No highest coefficient or previously
completed atomic milestone is awarded again.

The adjacent exact verifier checks the full Clifford/source norm
constants and complete one-axis hopping products, the coefficient
and margin arithmetic, and the first-cutoff prime powers. These
checks supplement the analytic proof for every cutoff; they do
not replace an interacting gauge integral.

This is a candidate closure of the existing positive-side supplier
B08.3.4 only, subject to the distinct final review. The lower-side
supplier B08.3.3, actual critical or residual witnesses in the
original cap under B08.3.5, compatible trajectory B08.4, and
critical locality/source identification B08.5 remain open.

[numerator]: ../../b08_actual_tuning_20261128/tuning/sources/full_ward_numerator_calibration.md
[determinant]: ../../b08_physical_conditioning_20261128/inputs/absolute_original_determinant_anchor.md
[partition]: ../../b08_tuning_existence_20261128/normalization/explicit_signed_partition_floor.md
