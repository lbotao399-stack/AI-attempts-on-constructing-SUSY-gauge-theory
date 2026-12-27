# Independent review of the exact mass threshold

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, 27 December 2026 UTC.

**Accept [Edge (1)–(7)](overlap_gap_edge_dec27.md) under its
stated hypotheses.** Proof commit **98899aee073136084ededbd46c22015620480d7c**,
blob **a9648f6db277b196b701e4601edabf87703885ae**.
[Checker](check_overlap_gap_edge_dec27.py) commit
**3837aae205afe6e6c0c2971fbfa9f1fe04bae51d**, blob
**9e697f27bff51210dddc41822ffc29a2cbebf742**.
I verified all 28 local proof and source blobs in the checker at
both commits. The second commit adds only the checker.

Keep [Application §1](overlap_gap_application_dec27.md) and
[Uniform (1)](overlap_gap_ward_uniform_dec27.md), including the
November hypotheses. This is one selected massless adjoint
Majorana half-overlap with periodic SU(2) links, four antiperiodic
spin axes, zero angle, trivial imposed center, fixed collar,
orientation, positive exponent, full saturations and one original
denominator. The coupling selection and zero vacuum energy are
essential. Positivity of a common gap is an input here.

## Parity and the endpoint

In the physical Hilbert space the full spin turn commutes with
translations and boosts. Its sign on a word is its parity by
[Symmetry, Theorems 2(b), 4(b)](overlap_schedule_symmetry_dec26.md).
All invariant vectors are even. Both parities occur by
[Sectors, Theorems 1, 5](overlap_schedule_sectors_dec26.md).

On bounded joint spectral subspaces the supercharges and their
adjoints are bounded, preserve the subspaces and reverse parity.
For a nonzero vector $\psi$ in either parity off zero, the spin
trace of [Cone (30)](overlap_forward_cone_dec26.md) gives
$2a\langle\psi,H\psi\rangle>0$ with Hamiltonian $H$ and $a>0$.
Thus some charge image in the other parity is nonzero. Exhaustion
by bounded annuli gives equality of the joint projection null sets
off zero. This uses [Generation, Corollary 2](overlap_schedule_generation_dec26.md)
to act on the whole space.

The positive spectrum is nonempty. Its lower edge stays away from
zero by Uniform. Bounded energy cuts of the joint support are compact
by the forward cone. Boosting a minimizing point to rest forces zero
spatial momentum there. Every other supported rest energy is at least
this minimum $m$. The orbit of $(m,\mathbf0)$ supplies every energy
above it in both parities.

For each nonzero supported momentum $p$, the energy $y$ under the
first-axis boost of rapidity $u$ in Edge (3) obeys
$$
 \left(\frac{dy}{du}\right)^2
 =y^2-(p^0)^2+(p^1)^2,\qquad
 e^u=\frac{y\pm\sqrt{y^2-(p^0)^2+(p^1)^2}}{p^0+p^1}.
$$
Each branch has positive absolute inverse Jacobian above the
minimum. Only one rapidity is critical. Hence Lebesgue null sets
pull back to null sets. Tonelli on bounded rapidity intervals and
strong continuity give zero projection at rapidity zero as well.
Conversely a positive-measure subset of $(r,s)$ with $m<r<s$ has
positive rapidity preimage for every supported $0<p^0<r$. Take a
nonzero vector in that energy range in either parity and integrate
over rapidity. This proves equivalence of the positive energy
measure classes with Lebesgue measure on $[m,\infty)$.

Consequently $m$ is in the support and $1_{\{m\}}(H)=0$. An atom
of invariant mass is allowed. The rational cuts $1_{(0,r)}(H)$
detect the strict inequality of the minimum with $r$ in the full
space and in each good sector. Their disintegration proves the
essential-infimum assertion even if the minimizing sectors have
measure zero.

## Arbitrarily small Euclidean balls

By Generation, Theorem 2(b), projecting the generating words to
odd parity gives a dense family in the odd space. Take any fixed
odd list and the vectors $[F(x)]$ of [Operators, Lemma 2(c)](overlap_schedule_operators_dec26.md)
at distinct points of the open positive half-space.
The reflected kernel $\langle[F(x)],[F(y)]\rangle$ is real analytic
jointly by Lemma 2(b). At $x=y$ the two sets of insertion points
are still separated by the reflection plane. Inside each tuple
equal times are permitted at distinct spatial points.

For a multi-index $\alpha$ take the forward differences of order
$\alpha$ divided by the step to power $|\alpha|$ and by $\alpha!$.
Mixed scalar products at independent step sizes converge by the
bivariate kernel derivatives. For identical orders the two squared
norms and the cross term have the same limit, giving norm convergence
of the difference quotients. For two orders the limiting inner
product equals the corresponding Taylor coefficient of the kernel.
On a smaller polydisc the squared norm of every vector-series tail
is bounded by the absolute double tail of this series. Its sum equals
$[F(x)]$ by the squared-distance calculation. Thus the point vector
is real analytic in norm.

Orthogonality to the smears in any chosen ball implies orthogonality
to the point vectors there by separated mollification. The ordered
configuration space is connected since one can move each point
through the half-space avoiding finitely many others. Analytic
continuation of the scalar products, integration and global odd
density prove odd density in that same ball. No restriction to a
fixed word length is available.

By Operators §1 the ratio in (4) is the Rayleigh quotient of
$e^{-tH}$ at $[F]$. All invariant vectors drop out by odd parity.
For every $\epsilon>0$ the odd band $[m,m+\epsilon)$ is nonzero.
Approximating one of its unit vectors gives
$$
 e^{-t(m+\epsilon)}
 \le \sup_F\frac{\omega((\mathbf\Theta F)T_{te_4}F)}
                   {\omega((\mathbf\Theta F)F)}
 \le e^{-tm}.
$$
Equality at a nonzero vector would require an energy eigenvector
at $m$. The kernels of both finite matrices coincide by injectivity
of $e^{-tH/2}$. The nested finite maxima therefore approach the
supremum from below. [Older fields (10)](overlap_schedule_older_fields_dec26.md)
keeps these separated products and reflections.
[Limits §1](overlap_schedule_limits_dec26.md) and
[Translations (1), (10)](overlap_schedule_translations_dec26.md)
apply entrywise before taking the quotient or enlarging the span.

## Exact tensor test

For $P_E=1_{[0,E]}(H)$, [Operators (24)](overlap_schedule_operators_dec26.md)
with heat parameter $1/(1+E)$ bounds each compressed field by
$C\exp(2)(1+E)^{N'}$ in the notation there. A derivative costs
at most $2E$ by the bounded generators. This applies to the stress
and improvement fields differentiated in
[Sector (4)](../mass_gap_20261227/gap_sector_dec27.md).
Norm continuity under translations on the band gives the point
compression from the decomposable smears. For $E\le m$ the band
consists of invariant vectors, so every derivative vanishes there.

Conversely assume all point compressions vanish at $E$.
On input energies at most $r<E$ the localized charge $L_R(e_0)$
and its adjoint then have output only above $E$. The first transfer
margin is $E-r>0$. On the subsequent band $(2^\ell E,2^{\ell+1}E]$,
$\ell\ge1$, the margin is at least $2^{\ell-1}E+(E-r)$.
One may insert the smooth transfer cutoff by approximating both
bounded spectral intervals by finite partitions. On each pair of
blocks the cutoff is one at every sampled transfer. Norm convergence
of the approximating translations and integrable tests give the
same matrix element in the limit.

For polynomial degree $k$ in the point bound the successive shell
majorants in Edge (7) reduce, up to constants depending on $E,r,N$,
to $R^{4-N}2^{\ell(k-N)}$. They sum for $N>k$ and tend to zero for
$N>\max(k,4)$. Application (6) gives
$\langle H\psi,A\Omega\rangle=0$ for $\psi=P_r\psi$ and every compact
local polynomial $A$. Cyclicity forces $H P_r=0$. Taking $r$ up to
$E$ **after** the large-radius limit excludes $(0,E)$, hence $E\le m$.
The endpoint follows from the earlier no-atom result. Uniform §4
has zero compression at $e/2$ for its starting energy $e$ and
$d=e/4$. Thus $m\ge e/2=2d$ for this choice.

I ran the pinned checker with Python 3.13.2, flags **-I -B -W error**
and SymPy 1.14.0. All 2,578 checks in 31 groups passed. Independently
I checked seven symbolic boost identities, 101 Taylor identities
for a complex vector polynomial in two real coordinates and 3,240
rational shell comparisons. These are finite tests. The variational
formula gives no decimal mass or finite-span convergence rate.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or scoring
authority.
