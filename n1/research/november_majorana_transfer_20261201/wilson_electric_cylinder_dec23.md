# Physical static estimates on Wilson cylinders, including the critical interval

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D01–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Target and bases](wilson_electric_time_target_dec22.md).

## 1. Only the charges that can be reached

Take the original Wilson action with time period $N=36b^2$,
$b=3^j$, spacing $a=1/(36b)$, $\beta=4/g^2=4\log N$,
$h=1/\beta$ and **all** $|m|\le1/2592$. The three spatial
periods are $L_1,N,N$. Take $L_1$ any integer multiple of $N$
at least $L_*(N)$ of [cylinder transport (1)](wilson_cylinder_transport_dec22.md),
blob **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**. Such a
threshold independent of the mass exists by
[parity (5)](wilson_cylinder_parity_dec22.md),
blob **2a28e6e8e13566af345503a96fb270e42eab5ce3**.
We keep periodic spatial spin and links, antiperiodic time
spin, negative Majorana exponent and charge divisor. Write
$Z_1$ for this vacuum, $Z_2$ for the one changing only the
long spatial spin. Thus $1\le Z_2/Z_1\le2$.

Use physical time transfer. In [energy §1](wilson_electric_energy_dec22.md)
take $T'$ in the indicated spatial centering. For a set $I$
of spatial sites let $\mathcal H(I)$ be the subspace invariant
under independent rotations at every site **outside** $I$.
Write $P_0$ for the neutral projection at all sites. For
$|I|\le C N^p$ with fixed $C,p$, uniformly even at arbitrarily
large $L_1$,
$$
 \boxed{\displaystyle
 \operatorname{Tr}_{\mathcal H(I)}(1-P_0)(T')^N
                           \le Z_1 e^{-cNh}.}                        \tag{1}
$$
Indeed in each irreducible list $l$ of doubled spins supported
in $I$, the trace counts the singlet multiplicity times the
dimension $d_l$. Use cylinder transport (2) with $M=N,D=L_1$,
writing $c_0>0$ for its constant and $u=e^{-4c_0Nh}$.
The ratio in (1) is at most
$$
  2\left[\left(\sum_{\substack{s\ge0\\{\rm doubled\ spins}}}
                                (s+1)u^s\right)^{|I|}-1\right]
              =2[(1-u)^{-2|I|}-1]\le C' N^p u .
$$
This also bounds the full trace on $\mathcal H(I)$ by
$(1+e^{-cNh})Z_1$. A fixed tensor of extra indices on which
the transfer acts trivially costs its dimension. In particular
one adjoint at any site has trace at most $e^{-\gamma Nh}Z_1$
for a fixed $\gamma>0$.

To apply (1) start with a neutral end, choosing $I$ to include
the endpoints of every used spatial link, the spatial projection
of every marked site, and all open static slots. A fixed physical
test box and all its touched cells give $O(N^{3/2})$ spatial
sites, including bounded enlargements. One may instead use a
polynomial union of these sets. Unmarked $B,K$, their powers,
$T'$, the static restrictions and projections commute with site
rotations on the complement. Spatial polynomial coefficients
commute there, and constant maps on the added indices commute
there. A coherent mark at specified sites transforms only on
the inserted color slots. Indeed rotate the integration variables
in its **whole** joint coherent integral, including the hopping
matrix and the end Fock vectors. The unchanged spatial density
is equivariant and the same holds after its inverse square
roots on both sides. This argument does not require a finite
range for an inverse spatial matrix. Adjoint operators satisfy
the same restriction.

Consequently each column and its compositions in the energy,
tail, time and interval arguments stay in $\mathcal H(I)$,
also before the endpoint Gauss projections. Imaginary powers
of the transfer preserve the reduction, so the smooth ratio
filters preserve it. In the hierarchy the seam integral gives
one neutral projection. Insert the restriction on the adjacent
cut and propagate it all the way around the trace as just
shown. Inside this space the orthogonal complement of the
neutral projection in each blank gap satisfies (1), irrespective
of choices on other gaps. In particular its Schatten $N/d$
norm after $d$ transitions is at most
$Z_1^{d/N}e^{-chd}$ for $0<d\le N$. The unrestricted traces
in the cube proofs must use this reduction on cylinders.
Summing the estimate over every site of the large circle
without first doing so need not give (1).

## 2. Sharp energy on the physical sign

For the neighboring fundamental and its dual at $x,y$ we have
$$
 \boxed{\displaystyle
 \limsup_{N\to\infty}\frac1{Nh}
       \log\frac{\operatorname{Tr}T_{xy}^N}{Z_1}\le-\frac12 .}       \tag{2}
$$
Here the upper limit includes the allowed masses, lengths,
sites and all three orientations. We give the argument since
a loss by an arbitrary small **fixed** constant in this exponent
would spoil the vanishing tail proof.

For either of the two spatial spin choices use
$v_N(l)=(Nh)^{-1}\log(Z_l^{\rm stat}/Z_{\rm vac})$ on the
multiplicity trace, with that choice's own vacuum, and allow
$-\infty$. Every competing list has rate at most
$\log(2)/(Nh)$ by cylinder transport (1),(2). Thus along
any sequence with input rate at least $-D_0$ all competing
$N$th roots are bounded by $e^{(D_0+1)h}$ times the input
root. For a fixed finite local list the group comparison
[holonomy pairs (2)](wilson_holonomy_pairs_dec20.md),
blob **0229e794ce0e25795fff57db32f843410f06f4c6**, applies.
We check the geometric hypotheses of this application.

* [Cylinder transport §2](wilson_cylinder_transport_dec22.md)
  verifies the two-cut comparison, local flatness, occupation,
  Gauss term and current estimates on these rectangles. For
  [spin comparison (2)](wilson_holonomy_spin_dec20.md),
  blob **ae656f3ca0b9d4b3870cb6ec70d400f2cdd0ce06**, use the
  bounded deficit $D_0+1$ in place of the local maximum.
  The entry tail above $e^{(D_0+2)h}$ uses $N$ powers with
  this same one-unit margin, uniformly for each fixed change.
  No count of possible sites is taken. The tests of
  [matrix current §§1–2](wilson_static_matrix_dec20.md)
  with a fixed root and endpoint fit in these lifts. Their
  bounds on the limiting potential are independent of the
  endpoint, since the infimum over the finite flows is taken
  on $\mathbb Z^3$ after passage to the limit. The harmonic
  argument therefore uses the same infinite counting Green
  function $G$. The spin product rule and the comparison
  [intertwiner (3)–(6)](wilson_static_intertwiner_dec20.md)
  use only these fixed tests and $1/N=o(h)$.
* Explicitly, for a group with Hermitian spin generators
  $J_x$ and $H=2\sum_{x,y\ {\rm slots}}G(x,y)J_x\cdot J_y$,
  write $\lambda_k$ for its least energy in doubled total
  spin $k$, $C_k=k(k+2)/4$ and $G_0=G(0,0)$. Take limits of
  the finitely many rates on a subsequence. Mapping a positive
  limiting weight copy to the root and applying the reverse
  map from the root to a least energy copy give
  $$
     v(l)=\max_{k\ {\rm present\ spins}}\{
                  v(k\ {\rm at\ root})+2G_0 C_k-\lambda_k\}.
                                                                    \tag{3}
  $$
  Each direction with finite input uses the bound just
  verified. With no finite input in one direction the
  other direction still excludes a finite output from an
  all-infinite negative side. The empty list has rate zero.
  Only groups of bounded diameter fixed before taking $N$
  large are needed.

First take the long spin antiperiodic. For the single-site
rates use [holonomy pairs §§2–4](wilson_holonomy_pairs_dec20.md).
For clarity, the supremum $s$ of the positive part of
$(v(k)+2G_0 C_k)/k$ over all positive **fixed** $k$ and
all sequences is at most $3G_0/2$. Indeed split into $k$
fundamentals in their highest spin using the reverse map
in (3). Their energy is $3G_0k/2$ plus the sum of $G(x,y)$
over distinct unordered pairs. Their rate is at most zero
in the limit. Send the fixed displacements apart afterwards.
If $s>0$, for each $k$ choose an odd fixed distance $d$ by
holonomy pairs (6) with $a=s$. Reflect in the gap giving a
mirror at that distance in the long axis. The opposite cut
is also a gap since $L_1$ is even. The empty half contributes
zero rate. With $G_d=G(0,d e_1)$, where $e_1$ is the long
unit step, (3) on the mirror pair and holonomy pairs (7) give
$$
 2(v(k)+2G_0 C_k)
 \le\max_{\substack{j'=0,2,\ldots,2k\\{\rm total\ spins}}}
       [s j'+2G_d(2C_k-C_{j'})]\le(2-1/144)s k .
$$
The reflected rate uses time period $N$ in its denominator,
even though the reflection trace itself uses $L_1$ cyclic
steps. This contradicts the supremum. Thus $v(k)\le-2G_0 C_k$.

For periodic spatial spin reflect the **single** site once
more, at any fixed odd distance $d$. By
[reflection (2)](wilson_holonomy_reflection_dec20.md)
the mirror pair and empty traces have the antiperiodic long
sign. Changing the divisor costs at most $2\log(2)/(Nh)$
in the doubled rate. The bound just proved and (3) give
$$
                 2v(k)\le -4(G_0-G_d) C_k .
$$
Send $d$ to infinity after the cutoff. This gives the same
single-site upper bound for periodic spin. Now use (3)
directly on the physical neighboring pair. Its spin $j'=0,2$
energies are $4 C_1(G_0-G(x,y))+2G(x,y)C_{j'}$.
The counting Laplacian at zero gives $6(G_0-G(x,y))=1$
and $G(x,y)>0$. The minimum is $4(3/4)/6=1/2$.
This proves (2). All subsequence comparisons are at fixed
supports with the same cap and uniform denominator bound.

## 3. The trial on this same geometry

Use the trial extending the unit matrix singlet in
[energy (7)](wilson_electric_energy_dec22.md). The
[real square (1)–(4)](wilson_neutral_square_dec20.md),
blob **954a664a97a5eaa7728ab30dc3cb28d55cf8c670**, uses
the paired cuts, fixed link bands and local kinetic flatness.
The latter holds by cylinder transport §2, and the high labels
on each tested bond obey the tile bound of
[cylinder passage §1](wilson_cylinder_passage_dec22.md).
The degree and number of bonds are fixed before passing to
the limit. Hence the square and its nonpositive second term
give the same upper bound by twice the mean squared gradient
times $h$, up to $o(h)$. The gradient on a pure gauge and
the approximation by finite path flows use the same fixed
lifts as (3). Thus [neutral Coulomb (2)](wilson_neutral_coulomb_dec20.md)
gives $h(1/2+\epsilon+o(1))$ for the upper bound on the
signed difference form of this trial. Its distance from
the original link is $O(\sqrt h)$ by the spatial bound in
[patches (1)](wilson_electric_patches_dec23.md), applied
to its fixed path telescoping. With (2) the excess proof
in energy §3 is unchanged. The spatial bound uses only
the vacuum thermal trace and is independent of this trial.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
