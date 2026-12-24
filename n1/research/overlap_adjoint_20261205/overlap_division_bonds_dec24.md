# Derivatives at separated bonds of an undivided Majorana word

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the site estimates (1)–(8)](overlap_division_sites_dec24.md)
at **0d088780c7712973b3dac82c0a161ef2745a6a41**.
Keep its $a,y_N,b_N,\varepsilon,\theta,S_{y_N}$ and the
real massless trajectory. All estimates here are for
sufficiently large depth at fixed reference coupling
and on the range of the vacuum bound.
No physical mass or resolvent floor will be introduced.

## 1. The estimate

For $m$ individual fine coordinates in their specified
order write
$$
        T(U)=\langle\Omega_+,X_{i_1}\cdots X_{i_m}\Psi(U)\rangle .
$$
Use a list of $k$ distinct bonds, and on each one a
single left derivative along a Lie algebra element of
norm at most one. Denote the mixed derivative by
$\partial_{\rm list}$. It acts on $T$ alone, with
coordinates and directions fixed. We allow the
directions to be evaluated at any field-dependent
values after differentiation. Also prescribe $q$
flag sites as in sites §1, writing $\mathcal B$ for
the joint event there. Assume
$$
 \begin{gathered}
       m+k+q\le a^{-1/2000},\\
 d\ge 10 a^{-1/100}
 \quad\text{between any two prescribed bonds or flag sites,
 and from each of these to any word site}.
 \end{gathered}                                                     \tag{1}
$$
Distance from a bond uses either endpoint, taking
the smaller distance. There is no separation requirement
between word sites. With $d\mu$ the microscopic gauge
product,
$$
 \boxed{\displaystyle
    \frac1{\mathcal Z}\int\mathbf1_{\mathcal B}
                 |\partial_{\rm list}T|\,d\mu
       \le e^{C_0V_0}
          [C(1+m)^{13/100}y_N^{\varepsilon/2}]^m
                     y_N^{-k/16} e^{-c S_{y_N}^2 q}.}              \tag{2}
$$
The proof needs the small factor on **every** derivative.
A bound by the norm of a local bilinear at a fixed
separation would give no such factor.

## 2. Which derivatives can be kept local

Use [words (2)–(3)](overlap_occupied_words_dec24.md)
with the centered field $\lambda+\chi$, keeping the
auxiliary contact integral of that identity. In field
order the change from $T$ is the constant $\mathrm i^m$
for even $m$ and both sides vanish for odd $m$.
Differentiating the undivided integral gives a sum over
partitions of the $k$ bonds into nonempty sets $J$.
Each set gives the insertion
$$
                \tfrac12\lambda^T C(\partial_J D)\lambda.          \tag{3}
$$
The label derivative of a product of distinct link
directions gives exactly one term per set partition.
No derivative of the gauge measure is taken.

Recall the [uniform Wilson gap](gauge_weight.md),
blob **b48862a87ad76d1e70707bb647f582671a73238f**.
On a fixed contour enclosing the positive spectrum
and avoiding the negative spectrum, take the resolvent
of the Hermitian Wilson kernel. Its entries are bounded
by $C e^{-c d}$ uniformly, by conjugation with
$e^{c\,{\rm dist}(\cdot,v)}$ and the resolvent identity
for the bounded nearest-neighbor perturbation. Apply
the contour formula for the positive projection
to $D=P_+\Pi+P_-(1-\Pi)$. For a nonempty $J$
the derivative inserts the Wilson hop variations
between successive resolvents in every order of $J$.
There is no mixed derivative of a single hop on
different bonds. In each order the two matrix endpoints
and the intervening bonds are therefore joined by a
walk with a factor $C^{1+|J|} e^{-c l}$, where $l$
is the sum of the distances between successive
members of this ordered list. This bound holds for
matrix entries **before** taking a common supremum
over all admitted fields and directions. In particular
the sum of those suprema over both endpoints with
weight $e^{c l/2}$ is at most $C^{1+|J|}$ for
each order, by summable exponentials and bounded
spin and color multiplicities.

Put $H=\lfloor a^{-1/100}\rfloor$ in this note,
a distance, and eventually take
$R=\lceil y_N^{1/32}\rceil$ with $100R<H$.
Discard to the error all partitions with a set of
size at least two, and in the singleton factors
all entries outside the radius-$H$ box of their
bond starts. Each error has at least one factor
$C e^{-c H}$. For an estimate with $d$ extra
uncentered letters, use the contact expansion
in words (2). The original centered sources
use the compensating field for their mutual
contact. An uncentered letter has no such
compensation. Thus the contact to retain is the
fine one on every pair **except** a pair of
original centered letters. Equivalently this
follows by expanding all $\lambda$'s as
centered columns and multiplying the joint source
polynomial by the fine contact exponential with
its original-original block set to zero.
In particular all contacts are bounded and
supported at equal sites. In these error estimates
one can charge $(1+m+d)^{C(m+d)}$ for all
possibilities. For the remaining centered letters
use sites (8) with $l_j=0$, including any flags
as ordinary labels of weight
$(1+m+2k+q)^{-13/50}$. The number of set
partitions, orders, spin choices and assignments
of tail pieces is at most $(1+m+k+q)^{C(m+k+q)}$
up to a fixed exponential. Thus the cost of
all such errors is at most
$$
  \exp\{C_0V_0-c' H+C(1+m+k+q)
                 \log(2+m+k+q+y_N)\}.
                                                                    \tag{4}
$$
We have dropped the flag gain here. Since
$S_{y_N}^2\le y_N$ eventually and
$y_N=x+N\ell$ while $a^{-1}=n_0 L^N$,
(1) makes this smaller than half the right
side of (2) after delay, also with a decreased
positive $c'$ in (4). The same estimate permits
further errors with a true-length factor
$e^{-c H}$ below. In the remaining main terms
the supports at different probes are disjoint
and separated from the original letters.
## 3. A localized equation at one good bond

Use a box of radius $5R$ at the bond. Call it good
if it contains no flag. If it is bad, keep (3)
unchanged and pay one flag, summing its possible
locations. On a good box take a lift with no
thermal seam there and a radial coordinate tree
gauge based at the bond start. The gauge can be
fixed at the evaluation point of the derivative.
The size of each interior link minus one is at
most $C R^2 \tau(y_N)$ by exchanging successive
links of paths in the tree gauge. The bound
applies through radius $4R$. The generator of
the varied bond in these coordinates still has
bounded norm and its adjoint color matrix has
trace zero. The local changes of frames can
be made simultaneously in all the disjoint
boxes. The equations used below are identities
at fixed links after the derivatives have been taken.

Use $D_0$ in this section for the free infinite
lattice operator with the same half normalization.
For $k,\omega$ of [bands (2)](overlap_occupied_bands_dec24.md),
its inverse Fourier multiplier off zero is
$$
             1-\frac{\mathrm i\slashed{\sin p}}{\omega(p)+k(p)} .
$$
Indeed the scalar plus gamma numerator in $D_0$
is $(\omega+k+\mathrm i\slashed{\sin p})/(2\omega)$,
and $(\omega+k)^2+\sin p\cdot\sin p=2\omega(\omega+k)$.
Each derivative of order $d'$ of this multiplier
near zero is bounded by $C_{d'} |p|^{-1-d'}$,
by $\omega+k=(\sin p\cdot\sin p)/(\omega-k)$ there.
Elsewhere it is smooth, including all other corners.
Its Fourier coefficients $G(v)$ obey
$$
                   |G(v)|\le C(1+|v|)^{-3}.
$$
To see this, use smooth dyadic annuli of radii $s$
through a fixed neighborhood of zero. Integration
by parts five times along a largest coordinate,
or the absolute integral on one annulus, gives
$C s^3(1+s|v|)^{-5}$. Sum the two geometric
ranges at $s|v|=1$ and include the smooth part.
The convolution $G D_0=1$ follows by Fourier
multiplication since the multiplier is integrable
and the kernel of $D_0$ is exponentially summable.

In coordinates relative to the bond start, keep
first the entries of (3) with $|u|,|w|\le R/16$,
where $u,w$ denote the two slots including their
site arguments and $|\cdot|$ on sites denotes
maximum distance. The other entries through $H$
have a summable envelope of total size at most
$C e^{-c R}$. Choose a scalar cutoff $\chi_R$
equal to one through radius $R/3$, zero from
$R/2$, between zero and one, of Lipschitz constant
$C/R$. For $|u|\le R/16$ use the row
$G_R(u,z)=G(u-z)\chi_R(z)$ on the box and zero
outside. In the fine Berezin algebra write
$$
    \lambda_u=(G_R D\lambda)_u+(B_R\lambda)_u,\qquad
              B_R(u,v)=1_{uv}-(G_R D)(u,v).                        \tag{5}
$$
Here $1_{uv}$ is the identity entry in the site
and slot basis. For each such $u$ we have
$$
 \begin{aligned}
    \sum_{\substack{v\\\mathrm{all\ slots}}}
           \sup_{\rm good}|B_R(u,v)| &\le C,\\
    \sum_{\substack{v:|v|\le R/8\\\mathrm{slots}}}
           \sup_{\rm good}|B_R(u,v)|
             &\le C(R^3\tau(y_N)+e^{-c R}),\\
    \sum_{\substack{v:|v|>H\\\mathrm{slots}}}
           \sup_{\rm good}|B_R(u,v)| &\le C e^{-c H}.               \tag{6}
 \end{aligned}
$$
To verify the common envelopes, compare the
Wilson contour to its free version at $|z|\le R/2$.
A resolvent difference inserts one hop difference.
Within radius $4R$ it costs $C R^2\tau(y_N)$
times the convolution of two exponentials.
An exterior hop costs a bounded amount times
that convolution restricted to walks exiting
radius $4R$. The row sum of this last envelope
is $C e^{-c R}$. Use the original spin character
in the free finite convolution, then periodize
the infinite one with its signs. Indeed summing
the free resolvent over the signed images solves
the finite resolvent identity. On the common
short lift all nontrivial images are exponentially
small in the period, and outside a local box
the tails have the stated exponential row sums.
The same comparison with a fixed hop derivative
gives an envelope of total size
$C(R^2\tau(y_N)+e^{-c R})$ over the two near
endpoints for the derivative error. This follows
by changing its two resolvents and the varied
hop one at a time with all other factors bounded
by their exponentials.

The absolute row sum of $G_R$ is at most $C R$.
Thus replacing the local product in (5) by its
free expression costs at most
$C(R^3\tau(y_N)+e^{-c R})$ in the first two
sums. In the free expression one has
$$
  1_{uv}-(G_R D_0)(u,v)
        =\sum_{\substack{z\\\mathrm{infinite\ lattice\ slots}}}
             G(u-z)(\chi_R(v)-\chi_R(z))D_0(z,v).
$$
The row sum is bounded by the Lipschitz constant
times $C R$ times a first exponential moment.
In this estimate one can restrict $|z|\le 2R$
first, since the rest has $|v|\le R/2$ if
the difference is nonzero and costs $C e^{-cR}$
after summation. For $|v|\le R/8$ there must
be a jump from $|z|>R/3$, giving the exponential
bound also there. For the third sum in (6)
apply the actual exponential kernel directly.
All the estimates are valid for the real
link values and common direction bounds, without
taking an absolute sum of suprema over an
unrestricted choice of a global frame.
## 4. Removing the short contraction

In the first term of (5), $(D\lambda)_z$ is
an equation insertion. In field order its
contraction with $\lambda_w$ is
$-(C^{-1})_{zw}$. The same contraction with
a centered field uses its fine part only.
This follows from integration by parts of
the undivided Berezin polynomial, or first
at positive mass with $D_m$ in both places
and then by continuity. It costs the sign
of moving the two letters together.
No other original or retained probe letter
has its site in the support of this equation.
Two equation terms in **different** boxes can
contract by $-(D C^{-1})_{zz'}$ in field order.
This has the factor $C e^{-c H}$ by the
separation. Indeed the complete rule follows
by the same integration by parts, differentiating
the other equation as a linear function of
$\lambda$. Drop these cross contractions with
the bound (4), using the $C R$ row bound for
each $G_R$ and the last line of (6) to drop
any distant $B_R$ tail before applying the rule.
Only exponential factors in $k\log(2+R)$ are
added to (4), which its proof allows.

Write $K$ for $C\partial D$ at the given
bond restricted on both endpoints to radius
$R/16$, keeping every color and spin there.
The surviving scalar in (3) from the equation is
$$
              \tfrac12\operatorname{Tr}(K G_R C^{-1}).
                                                                    \tag{7}
$$
Indeed the contraction gives the entrywise product
of $K$ with $-G_R C^{-1}$ divided by two,
and $K^T=-K$. With the free hop derivative
the trace is zero: its color factor on every
term is a single traceless adjoint generator,
and all other factors are color identities.
By the derivative error just proved and the
uniform entry bound on $G_R$, (7) therefore
costs at most $C(R^2\tau(y_N)+e^{-cR})$.

The second term of (5) supplies the two
letters $v,w$. For $|v|\le R/8$ the sum
of the absolute entry envelopes in (3),(6)
costs $C(R^3\tau(y_N)+e^{-c R})$. For
$R/8<|v|\le H$ their envelope sum is bounded
by $C$, with the two sites at distance at
least $R/16$. The former alternative and
the $e^{-cR}$ tail after (3) may have a
contact on converting to centered letters.
This contributes at most the same absolute
cost. The separated alternative has none.
At a bad box take both letters directly
with bounded envelope and possible contact.
The box contains one of at most $C R^4$
possible flag sites. Include its indicator
in the absolute estimate. No pair from
distinct boxes or from one box and the
original word has a contact in the retained
terms. An internal contact has adjacent
letters in the product of the even factors,
so the equation terms removed in (7) add
as **one trace** before taking absolute
values. In particular there is no extra
tracelessness assumption on a prescribed
individual color endpoint.

## 5. Summing at the same gauge field

For the original $m$ letters take
$\omega_j=(1+m)^{-13/50}$ and $l_j=0$
in sites (8). Keep every remaining probe
as an added group in sites §4, with unit
weights. Each group has at most three
labels. This includes the original $q$
flag sites as singleton groups. Different
groups have distance at least $a^{-1/100}$,
including after all the retained displacements,
and their total size is at most $3k+q\le
a^{-1/1000}$ after delay. A good box with
a separated pair can give both letters
the largest common length with
$K_* b_N L^{l_j}\le R/16$, where $K_*$
is the constant called $K$ in sites (1).
Then $L^{l_j}\le y_N$ and both together
gain $C (b_N/R)^\theta$. On all other
added labels take zero length. Every
coefficient multiplying a word has a
uniform envelope at its specified endpoints
from §§2–4. Thus those endpoints can now
be summed outside sites (8), keeping the
actual tags and links throughout.

After the marked-site bound, one good
derivative box therefore costs at most
$$
   C y_N^\varepsilon
       \left[(b_N/R)^\theta+R^3\tau(y_N)+e^{-cR}\right],
$$
including contacts and (7). A bad one
costs at most $C R^4 y_N^{2\varepsilon}
e^{-c S_{y_N}^2}$. Their sum is at most
$\tfrac12 y_N^{-1/16}$ eventually, since
$\theta/32-\varepsilon>1/16$,
$1/2-3/32-\varepsilon>1/16$ and
$S_{y_N}^2/\log y_N\to\infty$.
Each prescribed flag has cost at most
$e^{-c' S_{y_N}^2}$. The same choices
hold in the terminal factor of sites (8)
by using one uniform $C_*$ for (2) there.
All $k$ costs multiply inside a **single**
application of the marked-site estimate.
When $k=0$ use sites (8) directly.
For $k>0$ add the errors from (4), with
a common smaller rate. This proves (2)
in the original vacuum units.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
