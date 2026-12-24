# Reference inverse on every incoming array of the second block

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [domain (1)–(4)](overlap_full_activities_domain_dec24.md)
through **3671b24db3189684a8b7d4af979190ae78d8c341**.
Here the comparison inverse is canceled in the exact integrand.

## 1. Matrices for one integration

Use the bare $A=D_m$ on the original support or the incoming
reference of domain §2. With $L=A+Q^TQ$, put $G=L^{-1}$,
and for $V_3$ outgoing sites use
$$
 \begin{aligned}
 &3^{-6V_3}\operatorname{Pf}(CL),\qquad
        A_c=3(1-QGQ^T),\\
 &M=\sqrt3 GQ^T,\qquad H=G C^{-1}.
 \end{aligned}                                                       \tag{1}
$$
Here $H$ names the skew inverse as in
[C04 (1)](../openai_november_reproduction_20261201/overlap/C04_FULL_SOURCE_SCHUR_AND_ROOTED_NORM.md),
blob **8497573c13a93bec3cfa5aca769949ec03b0c01f**.
The retained exponent is $\chi^T C'A_c\chi/2$.
For independent left tags the additional exponent is
$\eta^T M\chi+\eta^T H\eta/2$. Equivalently, replace each
word in $\lambda$ by Wick expansion with mean $M\chi$ and
contraction $-H$. These signs follow by translation by
$G C^{-1}(\eta+\sqrt3 Q^T C'\chi)$ in the positive fine
quadratic. Read degree $n$ of the tag generator with
$(-1)^{n(n-1)/2}$ for the original ordered word.

On the initial support $\operatorname{Re} L\ge1/156$ by
[the first lift](overlap334-gap-review.md),
blob **1b396bd3aaa4aadceb57264674a95232204ae472**.
No such assertion on the unmodified $A_c$ at another
step will be used. A strictly accretive lift with the two
real identities of [measure §2](measure_and_chiral.md)
has $\operatorname{Pf}(CL)>0$ since the straight path to
the identity preserves both identities and accretivity.
The initial and retained periods have even temporal extent.

## 2. Local smooth extensions and the inverse series

We detail the extension because a Borel guard alone would
not supply the next real derivatives. Use
[guarded chunks §§1–3](../openai_november_reproduction_20261201/overlap/GUARDED_CHUNK_NETWORK_EXPANSION.md)
with the following changes. All radii in this section can
be fixed independently of the gauge polynomials $T_J$.
In particular the resulting matrices and the scalar
$\log\operatorname{Pf}(CL)$ have expansions in domain (1)
at **fixed** positive support and real derivative radii.

First construct the input $D_m$ on the bare collar. For the
Hermitian Wilson kernel $H_{\rm W}$,
$B=1-H_{\rm W}^2/256$ obeys $0\le B\le(511/512)1$
there. In the binomial series for
$\operatorname{sign} H_{\rm W}$ group consecutive powers
of $B$ in chunks of a fixed length $n$. At each site pair
multiply the block of $B^n$ by a smooth cutoff in its
squared Frobenius norm. It is one up to
$12(511/512)^{2n}$ and zero from four times this threshold.
The bound before the cutoff on the collar follows from the
operator norm, and the cutoff respects gauge transformations.
On arbitrary tuples the resulting block has norm at most
$2\sqrt{12}(511/512)^n$. Its dependence fits in a ball of
radius $2n+2$. Take $n$ sufficiently large that the last
bound times $(4n+5)^4$ is below $1/16$. Then take the support
exponent so the finite ball costs at most two, and the
ordered derivative radius small enough that the absolute
row and column sums are below $1/4$, through the required
order. Such a radius exists by compactness of these fixed
words. Fixed shorter remainders have finite sums.
Each term $B^{jn+l}$ uses $j$ such chunks followed by
$B^l$, $0\le l<n$, with the original binomial coefficient
and the left factor $H_{\rm W}/16$. The geometric bound
survives a root on any one of the factors by domain §1.
This constructs the extended input. Equalities on the collar
refer to the complete series there. If necessary project
a matrix on the identities
$$
    A=\mathrm{spinJ}\,\overline A\,\mathrm{spinJ}^{-1},
              \qquad A=\Gamma A^\dagger\Gamma                       \tag{2}
$$
by the two averages with their right sides. The involutions
commute since $\mathrm{spinJ}$ is real orthogonal and
commutes with the real $\Gamma$. They preserve the local
bounds upon transposing supports. Use these projections
also on the extension of $G$ below. They change no physical
first-lift value. The first $L$ is used only on the original
support. At an inherited integration the whole compact domain
is available.

For clarity let $\operatorname{Re}L\ge\lambda_0>0$,
$\|L\|\le M_1$ on the needed domain. Take
$t\ge\max(1,2M_1^2/\lambda_0)$, increasing it to exceed
$2\lambda_0$. Then $Y=1-L/t$ has norm at most
$q=(1-\lambda_0/t)^{1/2}<1$. Truncate the **local expansion**
of $Y$ at support size $T$, writing $Y=Y_0+E$.
At half the initial support exponent the tail in (1) of
domain is at most the original bound times $e^{-sT/2}$
where $s$ was the initial exponent. Choose $T$ so
$\|Y_0\|\le q_0=(1+q)/2$ on the needed domain.
A matrix entry of $Y_0$ uses only a ball of radius $T+1$.
For powers $Y_0^j$ through an integer $n'$ use the same
block cutoff with threshold $12q_0^{2j}$. The identity
power is unchanged. Choose $n'$ with
$$
     2\sqrt{12}\,(2n'(T+1)+3)^4 q_0^{n'}<1/16 .
$$
At sufficiently small positive radii the full chunk again
costs less than $1/4$ in row and column sums. For every
remainder $j<n'$ take its weighted sums at most four
times the displayed type of zero-order bound, reducing
radii. Thus the geometric construction of
$R_0=(1-Y_0)^{-1}$ has row and column sums at most
$$
    \frac{32\sqrt{12}}3
       \sum_{j\ge0\ \mathrm{powers}}(2j(T+1)+3)^4 q_0^j .
$$
The zero power is covered. Increase $T$ before the final
choice of $n'$ and the radii so this polynomial bound
times the tail is below $1/8$. Then $R_0 E$ costs less
than $1/8$. On the needed domain
$$
 \begin{aligned}
 G &= t^{-1}(1-R_0E)^{-1}R_0,\\
 \log\operatorname{Pf}(CL)
   &=\tfrac12\dim(L)\log t
    -\tfrac12\operatorname{Re}
        \sum_{j\ge1\ \mathrm{logarithm\ series}}
               \frac{\operatorname{Tr}(Y_0^j+(R_0 E)^j)}{j}.
 \end{aligned}                                                       \tag{3}
$$
Use $L=t(1-Y_0)(1-R_0 E)$ and the positive orientation.
Each trace here uses the original untwisted spin and real
adjoint color with the seam on hops. Taking the trace costs
at most twelve in the rooted matrix norm. The construction
off the initial domain is only a sum of smooth local functions.
No inverse or positivity there is needed. The formulas can
use any fixed finite number of derivatives, since the
radii are chosen after this number. Bounds on all fixed
words are uniform on the tori and in $0\le m\le1$.

## 3. The free outgoing form

For a coarse array $V$ evaluate $A_c$ at the lift
$U_e=R_e(V)$ of [reserve §1](overlap_full_activities_reserve_dec24.md),
using (3) and (2). Denote this matrix by $A_0(V)$.
Its expansion still has domain (1) at positive radii,
by projecting the connected supports and counting the
$81$ sites per cell. Take the next ternary map $Q'$ on
$V$. At identity links
$$
      \operatorname{Re} A_0\ge \tfrac1{168}\nabla^*\nabla,\qquad
      \operatorname{Re}(A_0+Q'^T Q')\ge\tfrac1{168}1                \tag{4}
$$
for the first outgoing reference. Here $\nabla$ lists
the four forward differences with the actual thermal signs,
in lattice counts. Indeed at identity
$\operatorname{Re} D_m\ge D^\dagger D\ge\nabla^*\nabla/28$
by [localized Wilson (3)](plaquette_low_mode_count.md),
blob **eabdc56e95619b72c8ac73711bea90fe9a2a365f**.
For an outgoing vector $x$ use $z=\sqrt3 GQ^Tx$. Then
$$
 \begin{aligned}
 \operatorname{Re}\langle x,A_0 x\rangle
   &=\operatorname{Re}\langle z,A z\rangle+\|\sqrt3 x-Qz\|^2,\\
 3\|\nabla x\|^2
   &\le 18\|\nabla z\|^2+32\|\sqrt3 x-Qz\|^2 .
 \end{aligned}
$$
In the second line $\|\nabla Qz\|\le3\|\nabla z\|$ by
telescoping the three fine translates, including the seam,
and $\|\nabla\|\le4$. Since $18\cdot28=504$, this proves
the first inequality in (4). Dropping the crossing differences
gives $\nabla^*\nabla\ge 1-Q'^TQ'$ by the path eigenvalues
$0,1,3$ in each of the four cell directions.
More generally a free lower coefficient $c\le1/28$
in front of $\nabla^*\nabla$ gives $c/6$ at the output.

## 4. Local diagonal correction

Write $B(V)=A_0(V)+Q'^TQ'$, with $\mu=1/168$ in (4),
and take $M_2\ge1$ dominating its absolute row and column
sums, including each entry's local expansion with weight
$e^{s|X|}$. Include the sum with one link derivative
in $M_2$, at a smaller radius if needed. We show that
a real nonnegative diagonal matrix $P(V)$ depending
locally on the coarse plaquettes satisfies
$$
   \operatorname{Re}(B(V)+P(V))\ge(\mu/2)1 .                         \tag{5}
$$
It vanishes whenever the coarse curvatures in its support
are below a fixed threshold.

Use all translates of cubes of side $l$, each characteristic
function multiplied by $l^{-2}$, so their squares sum to
one. The summed restricted form differs from the original
by at most
$$
         M_2 \sup_{n\ge1\ \mathrm{support\ sizes}}
                            n e^{-sn}/l
$$
in operator norm. Indeed the fraction of translates covering
one endpoint but not the other is at most the graph distance
divided by $l$, and the distance is at most the size of
the connected support. Choose $l$ making this less than
$\mu/8$. For an integer $T$ making $2 M_2 e^{-s T}<\mu/8$,
enlarge each cube by $T+3$ cells in every direction.
Take periods greater than $8(l+2T+6)$, possible uniformly
for sufficiently small spacing.

In this enlarged cube use tree frames from one corner
and move the spin cut outside the cube. At each link
an ordered path interchange uses at most
$16(l+2T+6)^2$ elementary faces. If all enlarged face
chords are below $\theta$, the link lengths in principal
coordinates are bounded by $32(l+2T+6)^2\theta$.
Compare the restricted matrix with the restricted free one,
conjugating by these frames. For supports of size at most
$T$ all entries used by the restricted form are in the
enlargement. Interpolate the links from identity there and
use the derivative sums. The longer terms cost less than
$\mu/8$ on the two arrays. Thus for
$32 M_2(l+2T+6)^2\theta\le\mu/8$ the restricted form has
real part at least $3\mu/4$. The cutoff and power expansions
above respect the endpoint rotations and the spin cut
since internal factors cancel and the Frobenius guards
are invariant. This comparison does not require extending
a small-curvature patch to a globally admitted small field.

In each enlarged cube use one minus the product of smooth
face cutoffs equal to one through $\theta/2$ and zero from
$\theta$ on. Multiply by $M_2+\mu$ and the squared cube
multiplier, and sum over cubes to form $P$. On a failing
cube the added scalar compensates the full norm bound there.
The localization loss proves (5). The matrix is scalar on
each site's spin and color. Thus the next input can use
$$
              A_{\rm out}(V)=A_0(V)+P(V) .                          \tag{6}
$$
It has the real identities and a fixed local expansion, and
at identity it equals $A_0$. On **every** array include
the compensating factor
$\exp(-\chi^T C'P\chi/2)$ and the difference
$\exp(\chi^TC'(A_c-A_0)\chi/2)$.
On a nonzero correction some nearby outgoing face has
chord at least $\theta/2$, hence is flagged in (1) of
[center](overlap_full_activities_center_dec24.md) for
$3R/\sqrt\beta<\theta/2$. The correction uses a fixed
bounded number of slots and has bounded coefficient cost
at any fixed retained radius. It changes neither the
operator in (1) nor the measure after recombination.

For the second output the same construction uses $\mu=1/1008$
if a further block is desired and the periods allow it.
In particular (5) is not a lower bound on the second
unmodified lift. No step uses a uniform gap for that matrix.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
