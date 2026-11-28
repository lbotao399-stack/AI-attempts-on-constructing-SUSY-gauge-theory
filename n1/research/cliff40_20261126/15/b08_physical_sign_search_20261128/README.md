# Complete original-current derivatives and the temporal-clover remainder

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
28 November 2026, America/Los_Angeles. Issue149, task `cliff40-15`;
continuation of PR166, original Wilson–Majorana route.
Exact input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

**Outcome:** the complete original `N=36` source calculation now has
certified real generator-derivative signs at both mass-cap endpoints.
The exact temporal-clover calculation also reduces its full quadratic
link remainder to explicit original marked operators. Neither result
supplies the required gauge-integrated endpoint signs or actual tuned
sequence. The reviewed score remains

\[
\boxed{\frac{2021}{50}+0=40.42<40.50.}
\]

Every original spinor output, color, site, clover leaf, thermal sign,
source ordering and independent gauge history is retained. The original
regulator, mass cap, coupling prescription, acceptance and ledger are
unchanged.

## 1. A complete nonzero original-current generator term

Use the original two-history numerator and determinant polynomials and
the weighted Haar generator from the preceding published packet.
The source calculation at the identity fields gives, for the original
one-history amplitudes,

\[
\widehat c_i=\widehat s_i=\widehat\tau_i=0,
\qquad
\mathcal L_{\beta,1}\widehat c_i
=\mathcal L_{\beta,1}\widehat s_i
=\mathcal L_{\beta,1}\widehat\tau_i=0.
\]

The second derivative is exactly twice the complete six-fermion
correlation. Each cubic source contains the original complete row

\[
\sum_{e,a}(X_{e,a}\chi)
\bigl[\lambda^TC(X_{e,a}D_W)\lambda\bigr]_{U=1},
\]

with the same formula for the original `S_0` and `T_0`. Its four
clover leaves cancel the links incident at the base, leaving48 links
over33 sites. Every output of the complete cubic chi and supercurrent
has1872 monomials and squared coefficient norm144. The corresponding
mixing row has720 monomials and squared coefficient norm72.
All six cross-Wick pairings remain; their full color/sign factor is−6.

The exact source table contains774816 nonzero scalar terms, collected
into5027 products by identities of the complete spatial sum. It retains
2304 chi/chi source-kind pairs and1152 mixing/chi source-kind pairs.
At two independent identity histories,

\[
(\mathcal L_{\beta,2}^{\,j}K_P)(1,1)
=(\mathcal L_{\beta,2}^{\,j}K_\delta)(1,1)=0,
\qquad 0\le j<4.
\]

The fourth derivatives have the exact allocation factor
`4!/(2!2!)=6`. On four histories, all residual-generator orders below
eight vanish, and the first possible allocation factor is
`8!/(2!)^4=2520`.

[Full source derivation](integrated_tuning/original_flat_generator_jets.md) ·
[complete coefficient table](integrated_tuning/complete_original_spatial_cubic_product_table.json).

## 2. Certified real evaluation at the original period36

The calculation retains

\[
36^4=1679616\quad\text{thermal Fourier labels},
\qquad
12\cdot36^4=20155392\quad\text{fermion coordinates}.
\]

The flat Wilson inverse has the exact gap bound

\[
D_W(1;m)^\dagger D_W(1;m)
\ge\sin^2(\pi/36)I\ge\frac1{324}I,
\qquad \|D_W(1;m)^{-1}\|\le18.
\]

An exact integer residual check at every lattice site certifies a
rational inverse candidate at each endpoint. The maximum residual
numerators are312922018 and284799554 over the common denominator
`2*2592^2*2^128`. Consequently the entire inverse-block errors are
bounded respectively by

\[
\frac{156461009}{98001321673230277477451886940349244899328},
\qquad
\frac{142399777}{98001321673230277477451886940349244899328},
\]

both strictly smaller than`2^(-108)`. Floating Fourier arithmetic
proposes the rational candidate; the proof uses the complete integer
residual and the exact gap.

For each endpoint the complete original source table is summed at
times11,12,13 over all46656 spatial sink sites. All

\[
5027\cdot46656\cdot3=703619136
\]

three-coefficient spatial summands are retained. Products, sums and
error propagation use exact integers. The rational error bound includes
every term quadratic and cubic in the inverse error.

The following strict open intervals enclose the full normalized fourth
derivatives. The denominator is the original flat Pfaffian squared;
it is nonzero by the full gap. The symbols `K_P`, `K_delta` and
`mathcal L_(beta,2)` have exactly the prior two-history meanings.

| Original mass | `(mathcal L_(beta,2)^4 K_P)(1,1)/w(m;1)^2` | `(mathcal L_(beta,2)^4 K_delta)(1,1)/w(m;1)^2` |
|---|---|---|
| `−1/2592` | `(24145889413382475203,24145889413382475205)/2^128` | `(57657668507227497793242,57657668507227497793244)/2^128` |
| `+1/2592` | `(64615512845141656216,64615512845141656218)/2^128` | `(57472798467163025326219,57472798467163025326221)/2^128` |

All four derivative signs are positive. These are derivatives of the
original full integrands at the identity fields. Their gauge integrals,
being total generator derivatives, are zero. The table therefore does
not give an integrated numerator sign or the physical mass functional.
It identifies an explicit nonzero term for the existing divergence
certificate search, including its full computable source formula.

[Complete rational proof](complete_seed/certified_complete_real_generator_derivatives.md) ·
[positive full certificate](complete_seed/full_rational_original_cubic_seed_positive.json) ·
[negative full certificate](complete_seed/full_rational_original_cubic_seed_negative.json).

## 3. Exact original electric-current identities

The original canonical normalization is retained:

\[
T=(2\kappa)^{-6N^3}M_gKM_g,
\qquad M_g=(vF_\kappa)^{1/2}.
\]

Normalizing the complete temporal clover cancels the scalar spatial
gauge-density derivative exactly, while retaining all fermionic
connection terms:

\[
T_{\chi^E}=\frac1\beta T
\sum_{x,i,j}\gamma_0\gamma_i F_\kappa^{-1/2}
\{D_i^j,F_\kappa[\lambda^j(x)]\}F_\kappa^{-1/2}T.
\]

For either complete incident link matrix and the original normalized
source, the exact ordered product rule is

\[
\begin{aligned}
&[U,T]U^{-1}\widehat\lambda_\kappa T
 +T\widehat\lambda_\kappa[U,T]U^{-1}\\
&\qquad=[U,T\widehat\lambda_\kappa T]U^{-1}
 -(UTU^{-1}-T)\widehat\lambda_\kappa(UTU^{-1}-T).
\end{aligned}
\]

The full auxiliary fundamental color trace removes the symmetric
second-order Haar derivative from the vector-vector part of this
quadratic remainder. The complete remainder contains the exact term
`−beta^(-1) T_(chi^E)`, together with all local density derivatives,
four one-bond kinetic-response/source cross terms, and the complete
left/right antisymmetric source-derivative terms. Their full ordered
formula, including every coefficient and open spinor index, is given
in the proof. The kinetic-score factors are unbounded on the entire
representation family, so the result is not a claim that the whole
remainder is a bounded first-order derivative or has a fixed sign.

[Complete normalized temporal clover](acceptance/complete_temporal_clover_commutator.md) ·
[entire color-traced remainder](ward_mass/complete_color_traced_remainder.md).

## 4. Full kinetic and thermal bounds

For the actual entire Wilson convolution, with every representation
and both fundamental multiplication branches retained,

\[
\|K^{-1/2}[U,K]K^{-1/2}\psi\|
\le\frac4\beta
\|\bigl(\sqrt{I+4\,\mathrm{Casimir}}+I\bigr)\psi\|,
\]

\[
\|K^{-1/4}[U,K]K^{-1/4}\|
\le\frac{12}{\sqrt\beta}\|K\|^{1/2},
\qquad \beta\ge4.
\]

The relative conjugated difference has the sharper full form bound

\[
\left|K^{-1/2}(UKU^{-1}-K)K^{-1/2}\right|
\le\frac2\beta\sqrt{I+4\,\mathrm{Casimir}}\otimes I_2.
\]

The ordinary half-power commutator is nevertheless unbounded as an
unweighted operator; the proof exhibits its entire-image witnesses.
The bounded quarter-power result concerns K. Noncommuting density
padding does not turn its fractional powers into physical powers of T.

For the complete positive original readout, both thermal images give
at`t=N/3`, `N>=36`, and`0<=epsilon<=1`,

\[
c_2(t+\varepsilon)\le c_2(t),\qquad
c_2(t-\varepsilon)
\le c_2(t)-2\varepsilon\partial_0^c c_2(t).
\]

This prices an outward time displacement by actual source data.
It does not orient the mixed numerator or eliminate the complete
current-bearing Casimir and density marks.

[Full analytic inequalities](ward_mass/complete_wilson_link_commutator.md).

## 5. Verification and exact remaining acceptance

The three declared primary local algebra checkers passed
`5+7+3=15` groups, containing`464+15276+195=15935` internal assertions.
The full period36 modular and rational calculations are separately
recorded; their lattice-entry counts are not new acceptance points.
Distinct reviewer replays are not counted as additional primary tests.

Both consistency validators and`18+7=25` repository tests passed on
the declared partial mirror, with42 relevant local files matched to
their exact input Git blobs. These validate accounting and provenance,
not the analytic proof. Hosted validation must be checked separately
on the actual published commit.

The source table was independently compared against direct complete
six-fermion contraction on an entire period-three lattice. Two distinct
agents reviewed the rational covariance and real interval calculation.
The kinetic and complete current proofs have separately attributed
analytic reviews. The authors, actual commands, full file hashes and
review limitations are recorded in the manifest and review receipts.
These are internal AI reviews, not external human refereeing or formal
proof verification.

The original requirement remains

\[
g_N^2=\frac{K_0}{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0,
\qquad |m_N|\le\frac1{2592}.
\]

No actual tuned mass or full interacting period36 integral was obtained.
The derivative calculation still needs a complete all-field divergence
certificate or another proof of the original integrated sign/residual.
The temporal-clover calculation still needs a relative estimate for its
entire marked remainder in the original mixed thermal current. An
absolute vacuum electric moment is not that estimate.

Two complete compatible sign leaves would give40.52. A complete
original residual construction would give40.60. Neither is established,
and no score subdivision or changed criterion is introduced.
