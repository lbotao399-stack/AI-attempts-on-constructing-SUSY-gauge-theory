# Signed full-current conditioning, inverse locality, and the separated quotient

29 November 2026, Asia/Shanghai. Task cliff40-15; Issue 149; PR 166.
Human owner: Li Botao. Actual AI: ChatGPT, GPT-6 Astra Pro,
with separately attributed authors and reviewers in each manuscript.

**Scientific input:** a1045ef91d6461db42e1b38ee3d5e332fe348456.
**Input tree:** 7107fb01737cc04c1a378f4d5963f386e9d84f99.
**Route:** original Wilson–Majorana at theta zero.

The packet proves a signed-mass extension of the entire original
current inverse, a new locality bound for that inverse, and an
explicit lower growth bound for the quotient left in the previous
absolute ordered-source estimate. The first two results retain
the complete signed source when restoring the complementary gauge
fields. The separate acceptance review records new mathematics but
no newly completed physical scoring obligation.

## 1. Full signed current inverse

The inherited degree-26 source constant and a sufficient explicit
running-coupling domain are

\[
c_{26}=\frac1{335542704525\cdot2^{254056}},\qquad
3\mid N,\quad N\ge c_{26}^{-2},\qquad
g_N^2=\frac1{\log N},\quad
-\frac{c_{26}}{2\log N}\le m\le\frac1{2592}.
\]

For this entire signed interval,

\[
\boxed{
\left\|[\langle\chi(x)\chi(y)^T\rangle_m C]_{x,y}^{-1}\right\|
\le\frac{\exp(1)\pi\,2^{38}49^4\log N}{3}.
}
\tag{1}
\]

The key extension of the complete Wilson disk, on the controlled
gauge fields and at negative mass, is

\[
D_W^\dagger D_W
\le2(m+4)\operatorname{Re}D_W-m(m+8)I
\le(3m+16)\operatorname{Re}D_W
\le16\operatorname{Re}D_W.
\]

It gives \(\operatorname{Re}D_W^{-1}\ge I/16\).
Two coefficient-uniform complete-source absorptions then restore
the full signed physical normalization. The actual scalar contact
is positive and the contact-normalized inverse also lies in the
operator disk with center \(16I\) and radius 16.

See [the complete signed proof](conditioning/signed_mass_full_current.md)
for every finite hypothesis, the explicit cutoff calculation,
both normalization factors, the contact bound and the disk.
The sufficient cutoff above is extremely large; (1) is not asserted
on the entire original finite prefix beginning at N=36.

## 2. New locality of that same full inverse

Let \(\operatorname{dist}_N(x,y)\) be the nearest-neighbor graph
distance on the original four-dimensional torus. All blocks keep
the four output spinors; the full spacetime matrix is inverted
before a block is read. On the same domain,

\[
\boxed{
\left\|
\left(
[\langle\chi(z)\chi(w)^T\rangle_m C]_{z,w}^{-1}
\right)_{x,y}
\right\|
\le
\frac{\exp(1)\pi\,2^{39}49^4\log N}{3}
\exp\!\left[
-\frac{c_{26}\operatorname{dist}_N(x,y)}{512\log N}
\right].
}
\tag{2}
\]

In particular its explicit lattice locality length divided by N
tends to zero:

\[
\frac{512\log N}{c_{26}N}\longrightarrow0.
\]

The proof uses both exact nonnormal inverse-energy identities,

\[
D_W^{-1}(\operatorname{Re}D_W)D_W^{-\dagger}
=
D_W^{-\dagger}(\operatorname{Re}D_W)D_W^{-1}
=
\operatorname{Re}D_W^{-1}.
\]

A scalar conjugation changes the original eight hopping terms by
at most \(u/32\), where \(u=c_{26}g^2\) is the inherited event
parameter. Its inverse quadratic-form difference is at most
one eighth of the original positive good-field current energy.
Conditioning the **whole source difference**, whose single-link
degree is still 26, retains that cancellation through the signed
integral. The weighted full current's Hermitian part is at least
one half of the original Hermitian part. The full coercivity
from section 1 then proves (2).

See [the complete locality proof](full_current_inverse_locality.md)
and its [distinct analytic review](conditioning/review_full_current_inverse_locality.md).
This is a theorem for the full current two-point inverse, including
its contact. It does not assert locality of all induced
higher-fermion sources or a mass-gap theorem.

## 3. What happens to the selected separated-current quotient

At zero bare mass, the complete degree-26 source law and an exact
finite-range inverse-polynomial identity give

\[
\begin{aligned}
0<c_2(N/3)
\le{}&
\frac{192N^3\log N}
{c_{26}\left[1-N^4\exp\!\left(
-\frac{(\log N)^2}{c_{26}^2}\right)\right]}\\
&\quad\cdot
\exp\!\left[-\frac{c_{26}N}{28\log N}\right].
\end{aligned}
\tag{3}
\]

The source retains its complete inverse remainder, all clover
rows and its full spatial sum. The degree-\(2\lfloor N/6\rfloor-1\)
polynomial has zero block between the two actual fermion sites,
so its exact remainder supplies (3). The good-event conditions
are displayed in the proof and follow, in particular, on the
sufficient tail in section 1.

The original positive transfer satisfies

\[
Z_N\le\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}.
\]

Therefore the exact selected quotient obeys

\[
\boxed{\begin{aligned}
&\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
{Z_Nc_2(N/3)}\\
&\quad\ge
\frac{c_{26}\left[1-N^4\exp\!\left(
-\frac{(\log N)^2}{c_{26}^2}\right)\right]}
{192N^3\log N}
\exp\!\left[\frac{c_{26}N}{28\log N}\right].
\end{aligned}}
\tag{4}
\]

It grows faster than every fixed power of N. Consequently,
a polynomial or logarithmic upper bound for that quotient cannot
repair the previous absolute remainder estimate at m=0.
Equation (4) does **not** lower-bound the actual Ward remainder.

See [the complete separated-current calculation](ward/actual_unmarked_ratio_growth.md)
and the [distinct review of this calculation and signed conditioning](current/review_signed_conditioning_and_ratio.md).

## 4. Acceptance

The [distinct complete-packet review](ward/whole_packet_acceptance_review.md)
read the immutable complete ledger, map 1.5, workflow and both
assessments. It explicitly considered a single bundled new
signed-current inverse/locality supplier under the existing
authorization for legitimate finer credit.

The new comparison concerns a scalar conjugation of the whole
current matrix. It does not express the actual ordered
score–fermion-density–Haar Ward source as that conjugation or
compare it with the original separated current. The small signed
interval also lies inside the inherited vanishing odd-sector
window, so it does not supply the critical-family source/locality
requirements of B08.5 or B09. The neighboring E05 and E07
requirements were checked separately.

The exact supported assessment remains

\[
\boxed{
\frac{1011}{25}+0=40.44,\qquad
\frac{81}{2}-\frac{1011}{25}=\frac3{50}.
}
\]

The ledger, criterion weights and both assessments are unchanged.
The original requirement remains open:

\[
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]

## 5. Verification and provenance

Two scripts supply **3+3=6 exact mathematical check groups**:

- The [signed-current verifier](conditioning/verify_signed_mass_full_current.py)
  checks the inherited constant and tail arithmetic, full
  noncommutative disk identities, and signed-source absorption.
- The [locality verifier](current/verify_full_current_inverse_locality.py)
  checks both nonnormal inverse-energy identities, ordered
  resolvents and similarity, and the complete rational constant
  chain.

Run from the repository root:

~~~sh
python -I -B n1/research/cliff40_20261126/15/b08_separated_current_20261129/conditioning/verify_signed_mass_full_current.py
python -I -B n1/research/cliff40_20261126/15/b08_separated_current_20261129/current/verify_full_current_inverse_locality.py
~~~

The original source probability, Clifford source sign, analyticity,
normalization and locality arguments are checked in the written
proofs and distinct reviews. The separated-current Chebyshev
calculation was independently reviewed analytically. Check-group
counts do not replace any of these arguments.

The [verification receipt](verification_receipt.json) records the
actual local execution; the [manifest](verification_manifest.json)
binds the packet's file bytes. Four immutable scientific input
hashes were also checked and are not counted as new mathematical
groups. Hosted bookkeeping validation belongs to the actual
publication commit and its observed merge checkout and is reported
separately in PR 166 after that checkout comparison.

No full interacting N=36 integral, new Lean declaration, general
theta result or physical mass-gap theorem was executed or claimed.
