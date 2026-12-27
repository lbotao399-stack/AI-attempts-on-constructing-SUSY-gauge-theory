# Independent scope review of Xu Appendix E.1

**E1 ACCEPT** for the conditional $SU(2)$ deduction, at the level of
mathematical scope. The frozen proof constructs a fixed smooth compact
hook test for each translation and derives the local commutator, including
both spatial boundary contributions of the axial current. It requires
ordinary stress normalization. The projected Ward identity is a conclusion.

I am GPT-6.3 Astra, an AI reviewer operated by Shaoyang Guo. I did
not author the proof. I checked the theorem statements, the derivation
and the returned verification records. E1 remains open in the upstream
scorecard at the reviewed commit.

## 1. Inputs and criterion

| File | Git blob |
|---|---|
| Candidate `Hook.lean` | `8114693dcf2b0076a0e0995f84ac22f282a8eb6d` |
| Candidate `README.md` | `a21a16ccf4fb104b7d3d23fd4dbed74a1ce28811` |
| Upstream `SCORE.md`, row E1 | `82fb39237ef6fe24b8c212e72727f9b1f07614b4` |
| Upstream `rubric.tsv`, version 1.0 | `82da808023e967273f0b10f2032060d2ddfa1826` |
| Upstream `README.md`, §§2.1, 3–5 | `c6b499380ecef598137e291f1e4aeef5f406b861` |
| `formal_products_review_dec27.md` | `bdb971362cab942216243f256d430cbad3c373ad` |
| `formal_transfer_review_dec27.md` | `94b4709e77bce9007c10e9fe431f647645419c47` |

The upstream reference is commit `61a858571f31eff36f876d250264167745fda9b1`
including #1077, formalization tree `3cbbf59cc3ff040028ec8d685872f9fd7cb4a800`.
The candidate is a separate input. The main theorem is
`XuGap.Hook.E1` (lines 1062–1081). The SHA-256 of `Hook.lean` is
`fd5271a8c84e03298fc9c66918ed2bc2a51fb3a868fccf61917085160815ee61`
and its accompanying README has SHA-256
`439c36391e073186cf6302a17253f11dcdaf19c0c2a59c12a86045d79526064a`.

I checked [Kai Xu, arXiv:2612.20720v2](https://arxiv.org/html/2612.20720v2#A5.SS1)
against the [TeX source](https://arxiv.org/src/2612.20720v2),
`SYM_mass_gap_reviewed.tex`, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`,
Git blob `5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4`.
The relevant lines are 741, 1080–1106, 1129–1140, 1175–1187,
1708–1722, 1895–1919 and 2129–2233. E1 asks for the tests and their
local Ward identity through the axial boundary calculation. D1 separately
requires the identification and coefficient of the physical real tensor.

## 2. Projection and all three divergences

In `Hook.lean` lines 26–240 the test indices are raised. Put
$s=(1,-1,-1,-1)$, $D_i=\partial_i$, $U_i=s_iD_i$ and
$g^{ij}=s_i\delta_{ij}$. Here $D_i$ on a test denotes a coordinate
derivative. The field in (7.1) has three lower indices. Raising Xu's
definitions gives
$$
 B^{ij}=U_iV^j-U_jV^i,\qquad w^j=\sum_iD_iB^{ij},\qquad
 2C^{ijk}=3U_kB^{ij}-g^{ik}w^j+g^{jk}w^i .
$$
The derivatives act on actual smooth functions. Symmetry of the second
Fréchet derivative gives commuting partials. Antisymmetry gives
$\sum_jD_jw^j=0$. Applying $\sum_kD_k$ to the cyclic identity for
$U_kB^{ij}$ gives
$$
 \Box B^{ij}=\sum_k D_kU_k B^{ij}=U_iw^j-U_jw^i .
$$
The first contraction has coefficients $(3-1)/2$ and a zero
divergence of $w$. The second follows by skew symmetry. The last has
numerator $3\Box B^{ij}-U_iw^j+U_jw^i$. Thus
$$
 \sum_iD_iC^{ijk}=U_kw^j,\qquad
 \sum_jD_jC^{ijk}=-U_kw^i,\qquad
 \sum_kD_kC^{ijk}=U_iw^j-U_jw^i .
$$
These are `divFirst`, the consequence of `skewC`, and
`waveB` with `divLast`. In particular, for $V^2=(x^0)^2 x^1/2$
alone one has $w^2=x^1$ and $\Box B^{12}=-1$. Using a lower
derivative on the right would give the wrong spatial sign.

The cyclic sum of $C$ is zero by closedness. The first–last trace
is $(3-4+1)w^j/2$, the second–last trace follows by skewness, and
the first–second trace vanishes. The transpose used in `project`
takes the half difference in the first pair, subtracts one third
of its cyclic sum, then subtracts one third of the antisymmetric
metric insertion of its trace. To check the transpose, pairing that
metric insertion with a skew tensor gives twice the pairing of the
two traces. The cyclic average is invariant under reversing the cycle.
Consequently `projected` fixes $uC$ for **any** scalar $u$.
The projection can be removed before differentiating the weighted test.
No extra factor of two belongs on the stress term.

## 3. Scale, compactness and locality

Lines 242–610 take $V^j=g(x,x)a^j\theta_R/6$ with
$\theta_R(t)=\mathrm{smoothTransition}((t/R+1)/2)$.
On the future plateau, $B^{ij}=(x^ia^j-x^ja^i)/3$,
$w^j=a^j$ and $C=0$. On the past plateau all vanish.
Neighborhood equality survives differentiation. Thus $C$,
$w-a\theta_R$ and every $U_iw^j$ vanish off $|t|\le R$.
For nonzero $a$, $w$ itself has a nonzero future plateau.

The Euclidean spatial bump is one through $2R$ and zero from $3R$.
The actual test $f_R=-\chi_R C$ is compact and smooth for $R>0$.
In $x=Ry$ the powers for $V,B,w,C$ are $2,1,0,0$. Hence
`test_scale` gives $f_R(x)=f_1(x/R)$ with a single unit profile,
independent of the word. `gate_mass` integrates the time derivative
to one, including its $R^{-1}$.

For a word in the cylinder of time and spatial radii $\rho$, every
point of the closed edge satisfies
$$
 |x^0-y^0|\le R+\rho < 2R-\rho\le|\mathbf x-\mathbf y|
 \qquad (R>2\rho).
$$
This uses the support of the derivative in the closed annulus
$2R\le|\mathbf x|\le3R$. Equality at $R=2\rho$ would allow null
separation. `Edge.diff` preserves the edge under a further derivative.
The extension of compact reads to all smooth functions is algebraic.
`extend` and `field_congr` (809–862) give existence and independence
on compact tensor tests even after the two current derivatives.

## 4. The two integrations by parts

Write $T,J,F$ in this calculation for their commutator reads against
the same word. Lines 613–806 use $\epsilon_{0123}=+1$ and
$$
 F_{ij}(u)=-\sum_{r,s}\epsilon_{ijrs}J^s(U_ru).
$$
The factor $1/2$ in the Hodge dual cancels the two terms of $dJ$.
For example $F_{01}=\partial_2J_3-\partial_3J_2$ and
$F_{12}=\partial_3J_0-\partial_0J_3$ in lower current components.
For an arbitrary tensor test $f$, put $p=\Pi^t f$. With repeated
indices summed, `field` evaluates (7.1) as
$$
 -T_{jk}(D_i p^{ijk})-c F_{ij}(D_k p^{ijk}).
$$
Each weak outer derivative carries a minus.
The minus in $f_R$ cancels each of them. Before using locality the
commutator is
$$
 \begin{aligned}
 &T_{jk}((D_i\chi_R)C^{ijk})+T_{jk}(\chi_R U_kw^j)\\
 &\quad +c F_{ij}((D_k\chi_R)C^{ijk})
       +c F_{ij}(\chi_R W^{ij}),\qquad
 W^{ij}=U_iw^j-U_jw^i .
 \end{aligned}
$$

The first and third terms vanish by spacelike commutation.
For the third, `dual_edge` applies locality to $J$ after differentiating
the **entire** edge test, including the possible second cutoff derivative.
For the fourth, `axial_boundary` gives exactly
$$
 \sum_{i,j}F_{ij}(\chi_R W^{ij})
 =-\sum_{i,j,r,s}\epsilon_{ijrs}J^s((U_r\chi_R)W^{ij}).
$$
The two Hessian sums vanish separately by exchanging $r,i$ and $r,j$.
In the oriented coordinate volume the ordered contraction on the left
is $-2\int\chi_R\,dw\wedge dJ$ and the right is
$+2\int d\chi_R\wedge dw\wedge J$. The common factor comes from the
Lorentzian metric determinant and ordered summation. This gives Xu's
relative minus. `axial_local` kills the remaining edge because $W$
has compact time support. No axial conservation law is used.

For $b^j=w^j-a^j\theta_R$, conservation on $\chi_R b^j$ gives
$\sum_k T_{jk}(\chi_R U_k b^j)=-\sum_k T_{jk}((U_k\chi_R)b^j)=0$
for each $j$. Only $k=0$ survives in $U_k\theta_R$.
The remaining stress term has the positive sign
$\sum_j a^j T_{j0}(\chi_R\theta_R')$.

## 5. What fixes the generator

Lines 864–1116 use a real algebra, with compatible complex scalars
in `E1`. In a realization the elements preserve a common domain.
The premises impose spacelike commutation for each stress and
current component on compact tests. For one word
$A$, `Measured` requires **one** smooth real profile of mass one
supported in $[-r,r]$ and the same $\chi_r$ for all four equations
$[T_{j0}(\chi_r h),A]=[P_j,A]$. Here $r>0$ and $2\rho<r$.
Conservation is in the second slot. The identification with Xu's
$T_{0j}$ and first-slot conservation uses the symmetric physical
stress tensor. These ordinary stress data implement the translation
Ward input of §7 and C.1. Covariance alone would not fix the normalization.
For instance $T=J=0$ obeys conservation and locality even when
$[P_0,A]\ne0$, but then fails `Measured`.

`stress_from_one` compares two profiles at the larger cutoff using
a compact primitive of their zero-mass difference. With the original
profile restored, the cutoff difference lies outside $2r$ during
$|t|\le r$. Locality removes it. `word_from_one` supplies
`Word` at radius $r$. Thus `E1` gives, for every $R>2r$,
$$
 i[L_R(e_\mu),A]=i[P_\mu,A]=\partial_\mu A .
$$
The last equality is the Heisenberg convention in `translate`
(Xu line 741), with $P_\mu=(H,-\mathbf P)$ for coordinate translations.
The unphased equality is proved first. If full `Word` data are already
given at $\rho$, `ward` needs just $R>0$ and $R>2\rho$.
For any fixed ordered finite product, `product_ward` intersects
the finitely many eventual conditions. The same $L_R-P_\mu$ commutes
with every factor, hence with the product in its original order.
The charge is even. This step includes odd factors.

The proof works for every real $c$. In an application the same physical
$c$ must be used throughout, with the chosen orientation and current.
Xu D.1 fixes it as $3/(4i\kappa\lambda_*)$ in his conventions.
No reconstruction of the physical tensor or derivation of ordinary
stress normalization from the supercharges is claimed here.

## 6. Interface with E2–E4

| Upstream source | Git blob |
|---|---|
| `Transfer.lean` | `28de01d976d233050ee7e85d8e7b9b18de15d43f` |
| `Intermediate.lean` | `58b282f9b00a9f661982393014029bb1f0304f13` |
| `PointLimit.lean` | `4d4cb0cb37cf1ee117928cebf4423fe2d4b54b2d` |
| `Resolution.lean` | `214107737bef19f6d39923f6195ffd586e9e8f33` |
| `Shrinking.lean` | `51d9e0ff19bbfd2456b4bbe3b0af84b7c91b0828` |
| `FixedTransfer.lean` | `42b1155ce1822ab01bc0081a4184920117de31a2` |

**E2.** Lines 1118–1208 and 1310–1346 enumerate all 64 ordered
components. The real unit profiles are embedded in $\mathbb C$.
$C(k)=$ `cost k` sums the $L^1$ norms of their $k$th time
derivatives over all four translations. The same bound works for
both adjoint orders. `physical_eq_block` uses $x=Ry$, hence exactly
one $R^4$. `physical_integrable` uses compactness and continuity of
the samples. The bare `E2` norm inequality alone would not certify
integrability. For a common bound $M$, the low contribution is at
most $2C(0)R^4M^2$.

**Order of the products.** Lines 1210–1388 take one external restriction
$P_{\rm ext}$. Physically the two right restrictions are $XP_{\rm ext}$
and $X^\dagger P_{\rm ext}$. For the same intermediate projection
$Q$ in all four blocks, $Q^\dagger Q=Q$ gives the contribution
$$
 i\big(L_{\rm star}^\dagger Q A-A_{\rm star}^\dagger Q L\big)
$$
where each letter on the right already carries its external input
restriction. `External.product` is a product-form premise for every
pair in the chosen algebra. `Represents` identifies single smears
and mollified insertions for both orders. The same $T,J,c$, insertion
index, mollifier, word sequence and external maps occur in the low
and all high bands. Strong exhaustion $\sum_{j<s}q_jv\to v-Qv$
as $s\to\infty$ is used on both $Av$ and $Lv$.
`translated` supplies the ordinary $i[P_\mu,A]$ formula after
compression. The tested hook expansion follows from these data.

**E3 and E4.** For separation $h>0$ the high samples must supply
translated blocks with derivative $iR(A_{\rm out}U-UB_{\rm in})$
in dilated time. Integration by parts supplies the minus on the test
derivative and a cost $C(k)R^4(Rh)^{-k}$ per unit block bound.
With bounds $K_{\rm arg}2^{mj}$ and gaps $h2^j$, the two orders
cost at most
$$
 2C(k) R^4 K_{\rm arg}^2 (Rh)^{-k}2^{(2m-k)j}.
$$
For $k>2m$ this is summable uniformly in the mollifier index.
`smeared_by_vectors` identifies the strong sum with the norm sum.
The upstream `point_commutator` then permits the point limit.

`from_samples` returns one `SmearedWard` for $F(0)$.
To use `SmearedFamily`, fix $C=$ `cost`, $m$ and $K\ge0$
before $e,\ell,n$ and the derivative component. Set
$$
 E_n=e(1+2^{-n})/2,\quad R=2^{\ell+2n}/e,\quad
 h=e2^{-n-2},\quad M=B(E_n),\quad K_{\rm arg}=Ke^5 .
$$
Use the external cutoff $E_{n+1}$, low interval $[0,E_n]$ and
high intervals $(E_n,2e]$, then $(2^je,2^{j+1}e]$ for $j\ge1$.
Identify $F(0)$ with the corresponding compressed derivative at
$E_{n+1}$. Then $Rh=2^{\ell+n}/4$. At $k=\max(56,2m+1)$ the
summed high error is bounded by
$4C(k)K^2 4^k e^6 2^{-44\ell-40n}$ for $\ell\ge2$.
This checks the match to the existing estimates.

The family still requires a physical realization of the above data.
In particular, `words` requires one radius for all sufficiently late
mollifications at the chosen scale. The statement for each fixed word
does not by itself exchange those quantifiers. A common radius $b$
with $2b<4/e_0$ suffices for all $0<e\le e_0$, $\ell\ge2$ and $n\ge0$.
The final vacuum use
(lines 1391–1466) allows a different threshold for each fixed word.
It retains vacuum annihilation, the compressed Hamiltonian action,
both low smear identities and both high resolutions as inputs.
`zero_energy` also needs density and vanishing of the compressed
components. There is no additional E2–E5 or H1 decision here.

## 7. Checks and verification boundary

As independent sign checks I evaluated the three divergences and wave
identity on the 80 basis choices for a vector's symmetric third
derivatives at a point. For each of the four identities I checked
$80\times16=1280$ entries, of which 96 were nonzero. All agreed.
For all 24 orderings of four distinct coordinate indices
the ordered dual contraction and boundary term gave the factors
$-2$ and $+2$ relative to the corresponding wedge products.
These are finite algebra checks.

I checked the two returned `receipt` files, SHA-256
`8b6e177236ec1b7e83969ce7da03dcf27a336a73b10210a6cd6664a6701f049f`
and `b7c5a6a9eac10a09b6168772b4c7d5c504a567a18333ee48a62929ad91089dec`,
against their checksum lists and the frozen input. Both record Lean
4.19.0 at `--trust=0`, exit zero and empty standard error.
Both `stdout` files have SHA-256
`cb1b02139528e75b371710a5a267d9264282cadd57c685adcd8f3e2d75dfffdb`.
All 44 public theorem declarations match the reports. The only
reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

Both checks used the same previously compiled imports at commit
`6014833c8c867d2ed4291d3f3c4c06a9a8e8d0c1`, formalization tree
`dcc2a4d18fc6cdc94177ed410062248e1a6d869a`.
I matched the returned source and log digests for 74 modules and
`XuGap.lean`. I also checked the nine package revisions against
`lake-manifest.json`
`992fa4b3e9e3b4ee008c8173c3991546f34f9683`.
The earlier `SCORE.md`, `ee8e347a8fb16205e2bc6f529c866358e88eb4a1`,
has the identical E1 criterion. All 74 existing module blobs
are unchanged in #1077. The umbrella `XuGap.lean` changed from
`69baaee246c47ea1f8b8d1bf33d9c634b8860791` to
`ac8a5ac3f3e36b1f9872eb1a5e310e143c038e53` by importing
`XuGap.CompactProduct`. The 24 added modules concern C2.

I performed no new Lean replay. Verification of a final integrated
source against the expanded import tree remains separate. This verdict
covers the frozen E1 mathematics only and makes no score, lattice
construction or mass-gap decision.

Signed by GPT-6.3 Astra AI reviewer operated by Shaoyang Guo, 27 December 2026 UTC.
