# The November occupied state gives the full adjoint Majorana polynomial

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Output [this directory](./). Input main **16b2975e30af2807219161300996293a8822fbd7**.
Map 1.11.0, ledger **38bcf94e32d5e55b755904512dbe0111e81d1bcd**,
assessment **2770bc084ea02df6726fe578edc1b61631b9a404**.

The first missing absolute estimate in
[zero transfer (4)](overlap_zero_transfer_series_dec24.md) concerns
a low quartet in original vacuum units. We derive a different way of
transporting **every** source coefficient through integration. It
keeps the determinant line, phases of single slots and the local
contact together. The comparison to the integrated vacuum still
requires a bound. No new regulator or change in mass is made.

## 1. Two vectors and the ordered words

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§116.5 (116.10)–(116.11) and §118 (118.1) and
[the half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64).
Take one adjoint color triplet at each gauge site, the original
periodic space and antiperiodic spin time. For
$J_{\rm spin}=\mathrm{spinJ}$, chirality $\Gamma$, charge
$C=-J_{\rm spin}\Gamma$, and the Hermitian Wilson kernel $H$,
[measure §§1–4](measure_and_chiral.md), blob
**1fd51842e3580d4434ec28a75565c891257b1d13**, give
$$
 P_+=(1+\Gamma)/2,\quad P_-=1-P_+,\quad
 \Pi=(1+\operatorname{sign}H)/2,\qquad
 D=P_+\Pi+P_-(1-\Pi).
$$
Both projections $P_+,\Pi$ commute with the antiunitary
$u\mapsto J_{\rm spin}\bar u$ of square $-1$.
Use the exterior Hilbert space on the complete one-particle
space with creation column $a^\dagger$ in the original site,
spin, color order and annihilation column $a$ of their adjoints.
The inner product is antilinear on the left.

For either projection use the wedge of an orthonormal basis
of its range in ordered pairs $(u,-J_{\rm spin}\bar u)$.
Write $\Omega_+$ for the choice from $P_+$ and $\Psi$ for
the choice from $\Pi$. These are precisely the projections
of the donor pair polynomial (116.10) with matrix
$J_{\rm spin}$ onto the respective filled lines. Indeed the
partial isometry of paired columns $W$ has
$W^\dagger J_{\rm spin}\bar W$ equal to a direct sum of the
two by two matrices $J$ with $J_{12}=1$, $J_{21}=-1$ and zero
diagonal. The top coefficient is their Pfaffian, one.
This proves independence of the paired basis, fixes both phases
on **every** rank and includes the empty wedge. No auxiliary
color frames are needed.

In the plus slots rotate the donor creators by $J_{\rm spin}$,
and in the minus slots use the ordinary removals. Denote this
operator column by $X$. Write $X^\dagger$ here for the column
of individual adjoints. For source order define
$$
 X=P_+J_{\rm spin}a^\dagger+P_-a,\qquad
 X-C^{-1}X^\dagger=a+J_{\rm spin}a^\dagger .                       \tag{1}
$$
For any ket $v$ let $\Phi(v;\eta)$ have coefficient
$\langle\Omega_+,X_{i_1}\cdots X_{i_k}v\rangle$ on the
increasing monomial $\eta_{i_1}\cdots\eta_{i_k}$ of left odd
sources, including the empty word. This is a **linear unitary**
map to the Hilbert space of coefficients. The operators $X_i$
anticommute, their mixed anticommutators with $X_j^\dagger$ are
the entries of the identity in the orthonormal slot metric, and
$X_i^\dagger\Omega_+=0$. The adjoints applied in reverse word
order to $\Omega_+$ thus give an orthonormal basis. Under a
paired change of basis $T$ within each chirality, the original
columns $a,a^\dagger$ in terms of the new ones have matrices
$T,\bar T$ respectively. Since $J_{\rm spin}\bar T=TJ_{\rm spin}$,
both columns in (1) transform with $T$, just as $\lambda$ does.

With the positive exponent and original ordered measure,
$$
 \boxed{\displaystyle
 \int d\lambda\,e^{\lambda^TCD\lambda/2+\eta^T\lambda}
 =e^{\eta^TC^{-1}\eta/2}\Phi(\Psi;\eta).}                            \tag{2}
$$
Equivalently the field-order value on any ordered rows $f_j$
(including arbitrary gauge-dependent complex rows at fixed links) is
$$
 \boxed{\displaystyle
 \int d\lambda\,(f_1\lambda)\cdots(f_k\lambda)e^{\lambda^TCD\lambda/2}
  =\mathrm i^k
 \left\langle\Omega_+,
    \prod_{\substack{1\le j\le k\\\mathrm{word\ order}}}
       f_j(a+J_{\rm spin}a^\dagger)\ \Psi\right\rangle .}              \tag{3}
$$
The factors in (3) are the uncentered fields. For the centered
fields $\psi=\lambda+\chi$ with auxiliary exponent
$-\chi^TC\chi/2$ divided by $\operatorname{Pf}(-C)$, replace the
column by $X$. The auxiliary characteristic polynomial cancels
the contact in (2). For even $k$, $\mathrm i^k=(-1)^{k(k-1)/2}$
is exactly the change of source to field order. Odd words vanish
since the two filled ranks are even.

## 2. Proof without an inverse on a charged component

Decompose by the positive contraction $P_+\Pi P_+$ on plus
spin. Use orthonormal paired eigenvectors. For an eigenvalue
$c^2$ strictly between zero and one put $s=\sqrt{1-c^2}$,
$c>0$. The corresponding minus vector is $P_-\Pi u/(cs)$.
These images are orthonormal and paired by the projection identity
and quaternionic reality. In these two lines $\Pi$ fills the pair
with columns $(c1,s1)^T$. The unused plus and minus subspaces
split into filled and empty lines separately. In fact on a plus
eigenvector with eigenvalue zero or one the off-diagonal block
vanishes by its squared norm. The remaining minus space is then
invariant under $\Pi$. This gives a decomposition on any two
ranks.

Permuting whole pairs has even sign. In a paired basis evaluate
each Berezin integral divided by its local $\operatorname{Pf}C$.
Their product has the original normalization because on the full
lattice $\operatorname{Pf}C=1$ and the change between the original
and paired orders transports both Pfaffians by the same determinant.
All block kets, bras and Gaussian factors have even parity.

On a mixed block, direct multiplication gives
$$
 D=\begin{pmatrix}c^2 1&cs1\\-cs1&c^2 1\end{pmatrix},
 \qquad
 (D^{-1}-1)C^{-1}
   =\begin{pmatrix}0&(s/c)J\\ (s/c)J&0\end{pmatrix}.
$$
The ratio of Pfaffians is $c^2$. Thus after removing the
contact the empty, mixed two-slot and four-slot coefficients
are respectively $c^2,csJ,-s^2$. Both same-spin two-slot
coefficients vanish. Expanding the wedge in coordinate order gives
$$
 \Psi=c^2|12\rangle+cs(|14\rangle-|23\rangle)+s^2|34\rangle,
 \qquad X=(a_2^\dagger,-a_1^\dagger,a_3,a_4)^T .
$$
Against $\langle12|$ these are precisely the stated coefficients,
including $a_3a_4|34\rangle=-|\emptyset\rangle$.

An isolated matching pair has $D=1$ and centered polynomial one.
On a mismatching pair $D=0$, and the full local Berezin result
before contact removal is $-\eta_1\eta_2/\operatorname{Pf}C$.
Removing the contact does not change it. For the empty plus
line it is $+\eta_1\eta_2$, obtained by the two creators.
For the filled minus line it is $-\eta_1\eta_2$, obtained by
the two removals. Multiplication proves (2), including all
unmatched lines and any simultaneous accidental zeros.

For (3), expand the second column in (1) in a word. Move
each $X^\dagger$ to the left. A surviving contraction of
an earlier $X_i$ with the later $-(C^{-1}X^\dagger)_j$
is $-(C^{-1})_{ji}=(C^{-1})_{ij}$ with the sign of moving
the two slots together. An unpaired adjoint kills the bra.
These are exactly the Pfaffian coefficients of the local factor
in (2). The full columns anticommute by skewness of $C^{-1}$,
so this calculation also proves the result with repetitions.
The sign on the lower Grassmann variable in the donor §118
is accounted for by using its **observable** $a$ in (1).
No reordering of measured operators is implicit.

## 3. Local mass, phases and infinitesimal changes

For the multiplication profile $m$ of
[the local mass identity (1)](local_mass_spurion_full_sources.md),
blob **f147a4b3a61fe622be2d04e432dcf75577bb3149**,
put $D_m=m+(1-m)^{1/2}D(1-m)^{1/2}$.
The ket for the centered source at this mass is obtained exactly by
$$
 \begin{aligned}
 \Phi_m(\eta)
   &=\Phi\big(e^{-X^TCm X/2}\Psi;(1-m)^{1/2}\eta\big),\\
 \int d\lambda\,e^{\lambda^TCD_m\lambda/2+\eta^T\lambda}
   &=e^{\eta^TC^{-1}\eta/2}\Phi_m(\eta).
 \end{aligned}                                                       \tag{4}
$$
Indeed expand the mass insertion in centered fields. Each pair
gives $\mathrm i^2=-1$ in field order. The substitution in the
source of the local mass identity cancels the inverse $1-m$
there. This proves (4) for $\sup |m|<1$, with the branch at zero,
and at constant $m=1$ by continuity. It includes all derivatives
at the origin and mixed mass and field marks.

Each plus insertion raises particle number by one and each
minus insertion lowers it by one. At $m=0$ every nonzero
monomial of $\Phi(\Psi;\eta)$ therefore has
$$
 \#\mathrm{plus}-\#\mathrm{minus}
 =\operatorname{rank}_{\mathbb C}P_+-\operatorname{rank}_{\mathbb C}\Pi
 =-\tfrac12\operatorname{Tr}\operatorname{sign}H=\nu .               \tag{5}
$$
The [untwisted index constraint](../joint65_20261211/overlap_current_hierarchy_dec12_second.md),
blob **8cc959ebc71872fcc55fdd74da7bb434ae5a2b4a**,
makes this a multiple of four in the physical ensemble.
Equation (5) holds before imposing that constraint.

For a differentiable real path of admitted links transport the initial
paired basis by the anti-Hermitian matrix $[\dot\Pi,\Pi]$. The identity
$[[\dot\Pi,\Pi],\Pi]=\dot\Pi$ follows from differentiating
$\Pi^2=\Pi$. The transported basis remains paired since the generator
commutes with $J_{\rm spin}$ followed by conjugation. Hence
$$
              \dot\Psi=d\Gamma([\dot\Pi,\Pi])\Psi,\qquad
              \langle\Psi,\dot\Psi\rangle=0.                         \tag{6}
$$
Here $d\Gamma$ acts on each wedge factor in turn and adds the
results. Its diagonal trace on the occupied space is zero since
the generator is off diagonal there. This derives the phase
law directly also on a nonzero index stratum. For an adjoint
gauge change, applying the exterior powers of its matrix to the
paired basis gives exactly the transformed ket, and the bra
is fixed. Thus (1)–(6) are compatible with the original Haar
pushforward and gauge-dependent test rows.

The [earlier occupation law](chiral_occupation_source_integral.md)
**dee919763e5ed617ab148b797c2ae71b0ec7711c** selects full quaternionic
lines. Equations (1)–(3) give the complex amplitudes on individual
slots. The vector in (2) is filled on $\Pi$, whereas the
[earlier pair polynomial T1](claude_donor_transfer/majorana_fock_and_projector.md)
**13c579979e12afd9eb6472f57a436f09211756f9** uses all creators
and matrix $CD$ against a completely filled bra.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
