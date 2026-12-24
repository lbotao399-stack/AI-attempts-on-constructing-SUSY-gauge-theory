# An infinite Wilson inverse and the conditional measure on each finite set of bonds

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana B08.5, C18, D01.2, D02.2, D04.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the target](wilson_zero_volume_target_dec24.md),
[cubes §1](wilson_zero_volume_cubes_dec24.md),
[spectrum (1)–(2)](wilson_zero_volume_spectrum_dec24.md)
and [propagation (1)–(6)](wilson_zero_volume_propagation_dec24.md)
through **68a8690bbf734305787d217d6c331260c3773bca**.

## 1. Local limits including inverse columns

Fix a sufficiently fine spacing and $0\le m\le1/2592$,
including zero. Increase $i$ to infinity, keeping $j$ and the
coupling fixed. Lift centered boxes with the spin seam outside
every fixed box eventually. A subsequence of the link laws
converges weakly on the countable product of copies of $SU(2)$
by compactness, using periodic extension of the links. Denote
any such limit by $\mathbb P$. It is translation invariant and
invariant under local gauge changes. By propagation (6) the
same subsequence and limit work for all spin signs.

For $l$ distinct fixed bonds, the marginal density is bounded
above by $(C\beta^{3/2})^l$ relative to probability Haar,
also in the limit. Indeed the one-link density bound of
cubes §1 is at most $Cr^{-3}\le C\beta^{3/2}$. Integrate
successively against the conditional law of each link for
nonnegative tests, with the bound independent of the others.
Pass first on continuous tests, then use domination. Hence
every bounded local Borel test passes on the same subsequence
by approximation in Haar $L^1$ at this fixed spacing.

In the infinite counting space on $\mathbb Z^4$ use the
bounded finite-range operators $D,K$ of target (1).
The Hermitian operator $A=\gamma_5D$ satisfies $A^2=|D|^2$
by chirality Hermiticity. For **every** infinite link field
$D$ and $D^\dagger$ have trivial square-summable kernel.
Indeed annihilation forces zero kinetic energy and the norm
of a parallel spinor is constant. For any projection $P$
on the twelve slots of each of $M$ fixed sites,
$$
   \mathbb E_{\mathbb P}\operatorname{Tr}
                P\mathbf1_{[0,t]}(|D|)P
       \le12M e^{-c/t^2},\qquad 0<t<b_1/\beta .                    \tag{1}
$$
For a continuous spectral test use polynomial approximation
on the common compact spectral interval of $A$. Every
polynomial entry eventually equals the infinite local formula
on the lifted configuration, by finite range. Majorize the
displayed indicator by continuous functions supported in
$[0,t+\delta]$ as functions of $|A|$. Apply spectrum (1) in
the first range, pass to the subsequence and then decrease
$\delta$ to zero. For the endpoint one may throughout use
a smaller fixed $b_1$.

The spectral integral therefore defines
$$
                         G=A^{-1}\gamma_5
$$
on every finitely supported vector simultaneously almost
surely. Indeed the sum of the column square norms on any
finite support is the local trace for the inverse square of
$|A|$, finite by (1) and layer integration. There are countably
many coordinate vectors. The same integral gives all fixed
powers, with all finite moments as in spectrum (2) without
its volume restriction. By the spectral theorem $DGf=f$ on
these vectors and $GDu=u$ on finitely supported $u$.
No bounded inverse on the full counting space is required.

On the selected subsequence the links and every finite set
of entries of the finite inverses converge jointly in law to
the links and these entries of $G$. The same holds with
$G$ replaced by $h(|D|)G$ for any fixed continuous $h$ on
the common spectral interval of $|D|$. Products of finitely
many entries converge in expectation, including with bounded
local Borel multipliers. To check the passage, cut out
$[-\delta,\delta]$ continuously from $A^{-1}$, retaining
$A^{-1}$ off $[-2\delta,2\delta]$. For a unit source on
$P$ the squared error is bounded by
$$
       \|h\|_\infty^2\operatorname{Tr}
            P |A|^{-2}\mathbf1_{[0,2\delta]}(|A|)P .
$$
By spectrum (1) its expectation has upper limit bounded by
$C M\|h\|_\infty^2 e^{-c'/\delta^2}$ as the side tends to
infinity, integrating separately below $b_0/N^2$ at a cost
$\le C M N^4 e^{-cV}$. Apply (1) for the infinite error.
For fixed cutoff the continuous calculation above applies.
Use spectrum (2) with any needed finite moments for large
sides and Hölder for products and approximation of the local
multipliers. In particular propagation (5) gives
$$
       \mathbb E_{\mathbb P}\|G(x,y)\|
                      \le C e^{-c |x-y|_1/\beta} .                  \tag{2}
$$
The distance here is the sum of the four absolute coordinate
differences in lattice units.

## 2. Finite changes of an infinite field

Work on the measurable set where all these inverse columns
exist in the counting space. Equivalently the spectral
integrals of the inverse square are finite at all sites.
This set has full probability. For an arbitrary change of
finitely many links let $\Delta=D'-D=P\Delta P$, now with
$P$ on the set of all endpoints, and put $H=PGP$ on that
finite space. Then
$$
 \boxed{\begin{aligned}
         1+\Delta H&\text{ is invertible},\\
         G'f&=Gf-GP(1+\Delta H)^{-1}\Delta PGf,\qquad
         PG'P=H(1+\Delta H)^{-1} .
 \end{aligned}}                                                     \tag{3}
$$
In fact if $(1+\Delta H)u=0$ on that space, $D'Gu=0$.
The absence of a square-summable kernel forces $Gu=0$ and
then $u=0$. Apply $D'$ to the displayed column formula to
obtain $f$. By uniqueness this is the spectral inverse column
of $D'$. Thus the full set just specified is stable under
**all** finite changes. These statements concern a full
set for one original field, with no exceptional set depending
on the values substituted.

For every field in this set, every pair of sites and every
such modification,
$$
                       \|G'(x,y)\|\le C .                            \tag{4}
$$
Indeed for a square-summable $u$ on the infinite lattice
the scalar $|u|$ satisfies the point bound
$|u(x)|^2\le C\langle u,K' u\rangle$. First prove it for
finite support by Fourier Cauchy–Schwarz with
$$
       \int_{[-\pi,\pi]^4}
           \frac{1}{\sum_{\rho\ {\rm axes}}4\sin^2(k_\rho/2)}
                 \frac{d^4k}{(2\pi)^4}<\infty ,
$$
then use the norm difference inequality and density.
Apply the real part identity to $u=G'f$ with a unit source
at $y$. The energy is at most $|u(y)|$, whence (4).

## 3. The conditional law

Let $B$ be a finite set of bonds. Use its endpoints in (3).
Starting at a field $U$, replace the links in $B$ by $v$.
Let $\Delta$ be the resulting change from $D(U)$, and use
$E_f$ of [patch §1](wilson_zero_volume_patch_dec24.md).
Define
$$
   R(U,v)=
       \exp\left(-\beta
           \sum_{\substack{f\ {\rm faces}\\\partial f\cap B\ne\varnothing}}
                         [E_f(U^{B,v})-E_f(U)]\right)
                     \det(1+\Delta H)^{1/2} .
$$
Use the positive square root. The determinant is real since
$\Delta^\dagger=\gamma_5\Delta\gamma_5$ and
$H^\dagger=\gamma_5 H\gamma_5$ by the Hermitian spectral
inverse and the full slot projection. Use
$\det(1+H\Delta)=\det(1+\Delta H)$. It is nonzero by (3) and
equals one without a change. Connectedness of the finite
product of link groups gives positivity.

For product probability Haar $dv$ the infinite conditional law is
$$
  \boxed{\displaystyle
      \mathbb P(dv\mid U_{B^c})
           =\frac{R(U,v)\,dv}{\int R(U,w)\,dw} .}                   \tag{5}
$$
In fact the right side depends only on the exterior. For
a second change $\Delta'$ multiply
$1+\Delta'H(1+\Delta H)^{-1}$ by $1+\Delta H$. The product
is $1+(\Delta+\Delta')H$. The gauge exponent telescopes and
the positive root multiplies. This proves independence of
the starting values and consistency on nested sets by Haar
integration, enlarging the endpoint space when needed.
A measurable exterior version uses identity links on $B$
as starting values, permitted by (3).

At finite volume the identical formula with the compressed
finite inverse holds almost surely by the determinant lemma,
nonnegativity of the Pfaffian, and integration of all other
links. At resampled zeros use zero density. As a function
of the links on incident faces and of the compressed inverse
this normalized integral against any continuous local test
is continuous at every infinite input of §2. The determinant
polynomial there has a positive minimum over all replacements.
For a bounded measurable extension use the square root of
the determinant modulus, with an arbitrary probability kernel
if the denominator vanishes. Apply joint convergence of §1
to the finite conditional identity including any bounded
continuous local exterior factor. A monotone class argument
gives (5). This proves the conditional equation for the
original positive Pfaffian, with no thermodynamic logarithm
of an infinite determinant.

## 4. Exponential control of distant changes

For any fixed finite $B$ let a second field $\widetilde U$
in the full set of §2 agree with $U$ on all links within
distance $R$ of the endpoints, where distance is measured in
the maximum norm. For $R$ large write $\chi$ for the indicator
of the sites within distance $R-2$ of those endpoints.
All hops meeting this indicator agree. Applying $G$ to
$D\chi\widetilde G P=\chi P+[D,\chi]\widetilde G P$
is legitimate because the columns after multiplication by
$\chi$ have finite support. It yields
$$
 P\widetilde G P-PGP=PG[D,\chi]\widetilde G P .
$$
By (4) the norm on the right is bounded by $C_B$ times
the sum of $\|G(x,z)\|$ over the fixed endpoints $x$ and
the two boundary layers $z$ of this cutoff. This bound is
independent of $\widetilde U$. Its mean by (2) is at most
$C_B (1+R)^3 e^{-c(R-3)/\beta}$.

The same assertion with a different constant holds for the
total variation difference of the two kernels in (5).
Indeed all determinants are bounded away from zero uniformly
at fixed $B$. From (3),
$(1+\Delta H)^{-1}=1-\Delta PG'P$, bounded by (4) and the
stencil, so the determinant and its positive reciprocal
have bounds depending only on $B$. Hence the determinant
root is Lipschitz in these bounded endpoint matrices on the
inputs concerned. The incident gauge factor is common and
positive. Divide both integrals by the integral of this
factor before normalizing to obtain the asserted estimate.
By Markov and summation over integer radii the differences
for a typical original field are eventually bounded by
$C_B e^{-c'R/\beta}$, simultaneously for every such second
field. Countably many finite sets can be used.

This continuity in the exterior with an almost-sure
reference does not prove uniqueness of the infinite gauge
law or decay of its even correlations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
