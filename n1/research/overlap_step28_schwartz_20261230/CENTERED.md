# Centered equation rows with the complete cross contractions

[Contact convention](CONTACTS.md) · [Raw equations](EQUATIONS.md) · [Force](FORCE.md) · [Construction](CONSTRUCTION.md) · [Audit](VERIFY.md)

The [Step 25 source note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bda7ea8b776786ac8ea654d938eb7bdda11b9c3a/n1/research/native_referee_source_packet111_20261230/PR1639-Step25-actual-raw-exact-separated-variation-to-centered-Wick-equation-deletions-dec30.md)
uses the local cubic contact and a separate estimate on contractions
to external sites. The theorems here give an exact finite identity,
including those external contractions, in the conventions of
`Paper.Target`. The central results are
[`Center.two_rows`](ChargeLimit/CenterDeletion.lean) and
[`Center.charged`](ChargeLimit/CenterCharged.lean).

## Direction of the transformation

Let $C$ be `onSpin chargeConj` and $X_i$ the exterior generators in
centered coordinates. A raw observable $A$ in the literal theory
is represented by $X=W_{-1}A$ where $W_t$ is the
[right-derivative contraction map](CONTACTS.md). Evaluation in the
centered law applies $W_1$ before the article's physical Gaussian.
The maps are inverse on the **whole** exterior algebra. At every
fixed gauge field, [`point`](ChargeLimit/CenterReading.lean) proves

\[
 \operatorname{fiber}_{V}(W_{-1}A)=
 \kappa\operatorname{Ber}\left(e^{\frac12\lambda^T C D\lambda} A\right),
 \qquad \kappa\ne0 .
\]

Here `Paper.fiber` is the actual two-copy kernel and
$D=D_{\rm ov}(V)$ includes the antiperiodic seams. No division by
a gauge-dependent vacuum occurs. The normalized centered reading
$\Omega$ is the ratio of the two Wilson-weighted **integrals**
of `fiber` at the observable and at $1$. The denominator is
[nonzero](ChargeLimit/CenterReading.lean) for every article cutoff.

With $\partial_p$ the right exterior derivative, put

\[
 \delta_i X=\sum_p C_{pi}\partial_pX,\qquad
 R_i X=XX_i+\delta_i X .
\]

[`insert`](ChargeLimit/CenterInsert.lean) gives
$W_{-1}(A\lambda_i)=R_i W_{-1}A$. Since $C^2=-1$ the ordered
contact is $C_{ij}=(-C^{-1})_{ij}$. In particular
[`triple`](ChargeLimit/CenterPair.lean) gives
$X_iX_jX_k+C_{ij}X_k-C_{ik}X_j+C_{jk}X_i$.
For the external article word let $X$ be its complete
$W_{-1}$ image. At [distinct sites](ChargeLimit/CenterWords.lean)
this is the ordered product of the unsubtracted bare fields,
with the same mixing matrix. At repeated sites the full map is
required.

## The insertion with a differentiated kernel

For any matrix $B$ such that $CB$ is skew let
$Q_B=\frac12\sum_{jk}(CB)_{jk}X_jX_k$,
$H_B=Q_B+\tfrac12\operatorname{Tr}B$ and
$(BX)_i=\sum_k B_{ik} X_k$ (the $X_k$ here are generators).
Define

\[
 T_B(X)=\sum_{p,k}B_{pk}
   \left[(\partial_p X)X_k+\tfrac12\delta_k(\partial_p X)\right].
\]

All these objects are polynomial in entries. In particular $B$
may have arbitrary rank. The two identities
[`form_right`](ChargeLimit/CenterForm.lean) and
[`full`](ChargeLimit/CenterCubic.lean) are

\[
 \begin{aligned}
 W_{-1}(A Q_B)&=XH_B-T_B(X),\\
 W_{-1}(A Q_B\lambda_i)&=
 X\left[Q_BX_i+\tfrac12\operatorname{Tr}(B)X_i-(BX)_i\right]
 +(\delta_i X)H_B-R_iT_B(X).
 \end{aligned}
\]

On the left $Q_B$ uses the raw generators. The trace follows from
$\sum_{jk}(CB)_{jk} C_{jk}=\operatorname{Tr}B$. The two single
cross contractions coincide by skewness and the last term of
$T_B$ contains the double contraction. The formula follows by
appending the odd root to the even quadratic with the right
Leibniz rule.

For the link equation take $B=D'$ from the [actual oriented
derivative](ChargeLimit/EquationOverlap.lean). Skewness holds
wherever the Wilson density is nonzero. For a separated root $i$,
$\delta_iX=0$. The genuine force insertion is
$-(g+Q_{D'})\lambda_i$, including the score $g$ and the overall
minus from integration by parts. Its internal polynomial is

\[
 -gX_i-Q_{D'}X_i-\tfrac12\operatorname{Tr}(D')X_i+(D'X)_i
\]

and its *additional* contribution is **plus** $R_i T_{D'}(X)$.
See [`hit_full`](ChargeLimit/CenterHit.lean) for unseparated
roots. Spin matrices, the reversed-link sign and the factor of
one half are then put back by [`link_full`](ChargeLimit/CenterLink.lean).

## The linear spin response

For a skew form the right derivative is $-(CD\lambda)_i$.
The [clover shift contraction](ChargeLimit/CenterSpinSlot.lean)
and [`spin_identity`](ChargeLimit/CenterSpin.lean) put the
physical response at $x,\alpha$ in the form

\[
 \sum_{a,t}\frac{\beta}{2}\sum_{j,k}
 F^a_{jk}(x)(\gamma_j\gamma_k)_{\alpha t}(DX)_{x,t,a}.
\]

For each linear slot $(DX)_i$ the additional term is
$\sum_q D_{iq}\delta_q X$, with exactly the same coefficient.
Here $F$ is the actual fine clover in Pauli units.

## What is deleted

Denote either internal row above by $Y$ and the corresponding
additional contribution by $E$. For the lattice positions $y_j$
of an arbitrary external word assume only $x\ne y_j$ for all $j$.
The sign, order, contact and integrability assertions together yield

\[
 \boxed{\ \Omega(XY)=-\Omega(E)\ } .
\]

In [`restricted`](ChargeLimit/CenterSupport.lean) the $p$ sum in
$T_{D'}$ can be restricted to the components at the $y_j$.
For the [spin cross term](ChargeLimit/CenterLinear.lean) the
$q$ sum can be restricted in exactly the same way. These are sets,
so coincident sites do not introduce extra multiplicities. All
dependence on repetitions stays in the exterior derivatives.
[`deletion`](ChargeLimit/CenterSplit.lean) justifies the integral
subtraction using a bounded measurable extension of each cross
term on the admitted set and the raw integrability theorem.
No bound on the unweighted logarithmic derivative is assumed.

For $u=\pm i$ set $P_uY=(Y-uJY)/2$ with $J$ the centered axial
quarter turn. Both internal rows are [odd](ChargeLimit/CenterOdd.lean),
so $JP_uY=uP_uY$. Assume the [index window](ChargeLimit/IndexWindow.lean),
distinct external sites and mixing rows of definite phase with
product $v$. [`charged`](ChargeLimit/CenterCharged.lean) gives

\[
 \Omega(XP_uY)=
 \begin{cases}
   -\Omega(E)&vu=1,\\
   0&vu\ne1 .
 \end{cases}
\]

This selection acts on the **centered** polynomial. The wrong
charge cancels [pointwise in the weighted integral](ChargeLimit/CenterSelect.lean).
The result is exact at fixed period. To obtain a separated
smallness estimate one needs bounds on the surviving overlap
and differentiated overlap contributions after signed vacuum
normalization. A pointwise bound on their matrix entries alone
does not control that normalization.

The [two-endpoint estimates](LOCALITY.md) give volume-independent
absolute sums for both matrix kernels on the Wilson support.

The [normalized estimates](CROSS.md) combine these sums with the
actual mixed external word and a positive-mass comparison.
