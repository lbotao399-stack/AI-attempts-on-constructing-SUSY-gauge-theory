# What the center displacement needs

Use the [immutable pins and main path abbreviations](README.md#pins-and-entry-points).
Donor and assembled file names here have prefix `YM/CF/`. A port reference
means the tree made by `formal/port.py assemble`. This is a declaration-level
audit, independent of whether intermediate port files elaborate.

## 1. The failed implication and its consumers

1. `Cubes/Refine.lean` 14–23, `Cube.More` and `links`, take a fermion
   step through two fine links on side $2N$. `Kea/Mant.lean` 10–39
   defines `TF`, `Candle`, `waveG`, `tax`, `freqD`, `matD` and
   `rise`. Each axis has a traceless real vector $d_\mu$ of fundamental
   phases. The matter phase per fermion step is twice its weight
   $\omega_j(d_\mu)$.
2. `Kea/Shift.lean` 10–16, `BallG` and `catchV`, give
   $B_{j\mu}=\exp(2iN\omega_j(d_\mu))$ and $z_{j\mu}^N=-B_{j\mu}$
   for a unit translation eigenvalue $z$. This $B_{j\mu}$ denotes a
   represented holonomy, distinct from a binary face background.
   `Kea/Cool.lean` 12–23 defines `Medal` by
   $\forall j\ \exists\mu:\ |1+B_{j\mu}|\ge l$.
   `gild` turns a positive margin into a lower bound on the angle scaled
   by $\pi/N$. `zipper` uses this, even $N$ and $j_{\rm depth}\ge1$
   to remove the floor from a donor momentum product. The weaker
   `popC` (`Kea/Shift.lean` 34–39) varies continuous angles and has
   no uniform positive margin.
3. `Sods/Toss.lean` 10–16 and `Sods/City.lean` 10–17,23–37 define
   one central wrap key per axis (`Hat`), its multiplication (`welt`)
   and its constant-phase gauge representative (`sun`, `dance`, `overt`).
   For the donor, `Matter/Mass.lean` 32–36 has charges 2 and 4 modulo
   five. In `Sods/Knot.lean` 9–31, `sir_t` and `sim` imply
   $B'_{j\mu}=z_{\rm ctr}^{q_j u_\mu}B_{j\mu}$.
   `zp_j` uses coprimality for **every** slot. `stripe` gets a common
   positive half-separation $A\le2$. If every shift failed `Medal` at
   $A$, choose one violating slot per shift. Two shifts failing on the
   same slot would have phase distance strictly below $2A$ along every
   axis, hence identical keys. This would inject $5^4$ shifts into
   45 slots. That contradiction gives `clears`.
4. The intended predicate is
   $\exists A\in(0,2]\ \forall N,d\ \exists u:\mathrm{Hat},\
   \mathrm{Medal}(N,\mathrm{sun}(d,u,2N),A)$.
   `Pic/Cash.lean` 13–27,32–43 places it in `Span.gap` and uses
   `clears` in `crop0`. `Nova/Gore.lean` 11–19,30–42
   (`Tab.orbit`, `rose`) needs measure-preserving partners with a lower
   weight comparison, a nearby small-field chart, and this good key. It
   uses `Nova/Suns.lean` 23 (`movesh`) and `Span.powV` to produce
   a large partner amplitude. This enters `Nova/Boot.lean` 13–30
   (`poised`), then `Nova/Alum.lean` 33–49 (`CoolR`, `Calder`).
   `Kea/Fleet.lean` 26 defines `AMP` from the donor inner product.
   An identification of that functional with one adjoint Majorana
   polynomial would itself require proof.

**Two independent failures in the frozen port.** `Sods/City.lean` 10–17
changes the key to `Fin 2` but still uses the five-component angle recipe,
whose sum on two slots is $-6\pi/5$. This is not an element of `TF`.
Repair it mathematically by taking $(-\pi,\pi)$. Now `dance` and the
phase multiplication in `sim` are valid as identities. Port
`Matter/Mass.lean` 19–44 gives $z_{\rm ctr}=-1$, $q_j=0$ and
`central_matter`. Thus `zp` is constantly one, so `zp_j`,
`stripe` and the bad-shift injection all fail. The fact $16>3$
cannot recover the argument. `Sods/Knot.lean` is unchanged from donor.

**Counterexample to the conclusion itself.** In every direction choose
$d_\mu=(\pi/(4N),-\pi/(4N))$. This satisfies
`Sods/Zone.lean` 30 (`speedB` at $2N$). The port's
`Kea/Mant.lean` 31–39 has weights $2d_0,d_0+d_1,2d_1$,
so $B_{j\mu}=(-1,1,-1)_j$ for each $\mu$. Every central key preserves
this tuple. Both charged colors now allow zero momentum, on all axes
including time. The actual half-overlap has eight complex zeros by §3.
The untwisted toron has unit plaquettes, so a stronger admissibility
condition on plaquette error alone cannot fix the failure.

**A valid reduced statement.** For any commuting toron choose one axis
$a$ and allow either no displacement or addition of
$(\pi/(4N),-\pi/(4N))$ to $d_a$. The charged holonomies there are a
conjugate pair $z,\bar z$ and both change sign. The neutral one is 1.
Since $|1+z|^2+|1-z|^2=4$, one choice achieves `Medal` with
$l=\sqrt2$. Both choices obey `slowT` at $2N$ if the initial chart
obeys `speedB` there. This margin is sharp for this pair of choices
(take both charged holonomies purely imaginary on that axis and $-1$
on the others). The displacement is **noncentral**. The same fixed
left multiplications on generic noncommuting links can change plaquettes,
support and weights. This gives no `Tab.orbit` or `rose` replacement
for a gauge integral. A central shift has exactly the original margin.

## 2. Source-side interfaces and basis transport

The lowest-level port interface is `Lat.frame SU.matter U cut` in
`Lattice/Frame.lean` 16–46,63–76 with $U:\mathrm{RLink}\ N\ \mathrm{SU.E}$,
$cut:\mathrm{Site}\ N$ and spinor index `Lat.Tx N SU.Slot`.
Use last-site cuts in all four directions, and apply `WilsonFrame.overlap`
to that frame. For the donor refined toron, use `Cube.links` first.
The main D11 operator instead takes the actual $N^4$ periodic links
directly. The refined constant-angle example and seam representative
have the same represented cycle holonomies up to simultaneous conjugation.
No changes of a gauge integral between meshes are involved.

The assembled `Matter/Rep.lean` 27–31,78–89,119–124 uses
`Slot = Fin 1 × Fin 3` and the normalized symmetric square. To compare
to Cartesian adjoint components use the following map to `Sheet`,
with $P$ the invariant `Pair.pairing` in `Matter/Pair.lean` 22–33.
$$
T=\frac{i}{\sqrt2}
\begin{pmatrix}-1&i&0\\0&0&\sqrt2\\1&i&0\end{pmatrix},
\quad T^\dagger T=1,\quad T^t P T=1,\quad\det T=1 .
$$
Indeed $Tv$ is the normalized symmetric tensor of
$i(v\cdot\sigma)i\sigma_2/\sqrt2$ with its off-diagonal slot multiplied
by $\sqrt2$. Since $U i\sigma_2 U^t=i\sigma_2$, the symmetric square
intertwines $T\,\mathrm{Ad}(U)$ with `SU.each (SU.fund U)` acting
on $T$. This also follows by polynomial expansion in the quaternion
entries as in `check_flat.py`. Consequently the same fixed color change
transports both $D$ by similarity and $C D$ by congruence (the color
factor in port coordinates is $P$). The determinant of the basis change
is one on the full space. Transport source rows by substitution too.

`FlatOperator.lean` uses $n+1=N$, coordinate reduction of `Site` to
`Fin (n+1)`, and Cartesian Pauli axes $I,J,K=-i\sigma_{1,2,3}$
respectively. `prodQ`, `conjugation` and `bitFormula` compute
the actual wrap action including arbitrary link signs. `forward` reads
the next site, `adjoint` the previous link. Their matrices are adjoints
since the signed color maps in this basis are real diagonal involutions.
The four monomial actions are the Euclidean chiral gammas with upper-right
blocks $-i\sigma_1,-i\sigma_2,-i\sigma_3,1$, and $\Gamma$ is the diagonal
grading of `Lattice/Cliff.lean` 13–73. `wilson`, `hermitian` and
`overlap` implement `Operator/Gap.lean` 21–48 and
`Lattice/Overlap.lean` 14–64 on fields. Specialize `Scalars` to
ordinary complex operations, including $v/2$ and $iv$. Supply an
orthonormal eigenbasis of Hermitian $H$ as `Diagonalization` with real
eigenvalues, real scaling of complex entries and the negative-eigenvalue
bit. The gapped spectrum avoids zero. `Operator/Series.lean` 138–140
(`signRoles`, `polarity_spectral`) then identifies `finiteSign`
with the donor sign. `kernel_of_diagonal` derives the vanishing result.
The existence and identification of this basis are source-level inputs.

The standalone client `FlatClasses.cutKernel` takes four lift labels,
an arbitrary lift sign per axis, arbitrary link signs, the finite spectral
action, nontrivial flux and the triangle condition. It concludes that
some full four-spin column embeds into the kernel. `recoverFour` and
`recoverEight` are coordinate left inverses. The only additional
requirement to use this conclusion for arbitrary projectively flat
representatives is transport to the wrap normal form in §4. None of
these interface names require modifying `formal/`.

## 3. Exact finite spectrum and sign

For a flat represented connection use simultaneous unitary diagonalization
of its cycle holonomies. In each color $j$ let $z_\mu=e^{ip_\mu}$ run
through all $N$ roots of $z_\mu^N=-B_{j\mu}$ independently. The corresponding
normalized plane waves are orthogonal by finite geometric sums, give
$3N^4$ color-site states, and satisfy the outgoing seam condition.
For $A=H_0$ the Wilson frame gives
$$
 A=w+iG,\qquad G=\sum_\mu\gamma_\mu\sin p_\mu,\qquad
 w=-1+\sum_\mu(1-\cos p_\mu),\qquad H=\Gamma A .
$$
Write $r^2=w^2+|\sin p|^2=1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)$.
The Clifford relations imply $H^2=r^2$, and $\mathrm{tr}\,H=0$.
The eigenvalues are $\pm r$ twice each. With the **positive** square
root $r\ge1$, the sign is $H/r$ and
$$
 D=(1+A/r)/2,\qquad
 \operatorname{spec}D=\{(1+(w\pm i|\sin p|)/r)/2\}\quad
 \text{twice each},\qquad
 D^\dagger D=v\,1,\quad v=(1+w/r)/2.
$$
This is also the `atom_H0`, `atom_square`, `atomS`, `scale`
calculation in `Lattice/Symbol.lean` 44–46,58–61,84–98,108–110.
A zero requires vanishing sines and negative $w$, hence all $z_\mu=1$.
At every other corner $w>0$ and $D=1$. A single all-periodic color
contributes exactly four kernel dimensions, two per chirality. The
mass polynomial for $D_m=m+(1-m)D$ is
$$
 p_m=\operatorname{Pf}(CD_m)=\prod_{j,p}\big(v+(1-v)m^2\big).
$$
Each spin determinant is the square of the displayed factor. The
polynomial sign follows globally from $p_1=1$, in site, spin, color
order with positive Berezin exponent and $C=\mathrm{spinJ}^{-1}\Gamma$.
A single spin $C$ has Pfaffian $-1$ and the full $C$ has Pfaffian
$(-1)^{3N^4}=1$. No choice of sign per momentum, projected Weyl
determinant or second field is used.

For $w<0$, $v\ge(1+w)/2=\sum_\mu |1-z_\mu|^2/4$ by $r\ge1$.
For $w\ge0$, $v\ge1/2$. Thus $v\ge |1-z_a|^2/8$ on any one axis.
If a color has $|1+B_{ja}|\ge\delta>0$, then $N|1-z_a|\ge\delta$.
For $N\ge2$, $\delta\le2$ this gives $\sqrt v\ge\delta/(2N)$ by the
same split. Moreover $\prod_{z_a^N=-B_{ja}}|1-z_a|^2=|1+B_{ja}|^2$.
Choosing an axis separately per color at a common margin gives
$$
 \sigma_{\min}(D)\ge\delta/(2N),\qquad
 p_0\ge(\delta^2/8^N)^{3N^3}.
$$

## 4. Which sectors actually have flat zeros

The binary periods $b_{\mu\nu}$ are ordered $12,13,14,23,24,34$.
Let $h=b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}\bmod 2$.
In the flat case the corrected faces are one. The represented connection
develops to a trivial one on the universal cover by path independence
around elementary squares. Identifying opposite faces leaves constant
commuting adjoint holonomies. Lift the site gauge transformations
individually to SU(2). Fundamental cycle lifts commute up to
$(-1)^{b_{\mu\nu}}$, obtained by tiling a cycle commutator with central
plaquettes. Arbitrary remaining link signs drop out of the adjoint
matrix. Conversely, constant lifts on outgoing wraps realize exactly
the sheet $B_{\mu\nu}(x)=b_{\mu\nu}1_{x_\mu=N-1}1_{x_\nu=N-1}$.

* For $b=0$ the lifts commute and lie in a common torus. Neutral color
  sees four AP signs. The conjugate pair cancels all four only if every
  fundamental cycle is traceless, i.e. all four are the same imaginary
  unit up to signs. Then the complex nullity is eight. Otherwise it is zero.
* For $b\ne0$ an anticommuting pair must be purely imaginary (conjugation
  negates each trace), on orthogonal axes (their anticommutator vanishes).
  Choose axes $I,J$. Every other cycle equals $\pm I^{u_\mu}J^{v_\mu}$
  since the common centralizer of the pair consists of signs and such a
  product realizes either commutator bit independently. Thus
  $b=u\wedge v$ has binary rank two. Conversely if $h=0$ and $b\ne0$,
  permute axes to $b_{12}=1$, take the first two bit columns $(1,0),(0,1)$
  and subsequent ones $(b_{2j},b_{1j})$. Parity supplies the last entry.
  The three adjoint sign characters are $v,u,u+v$. A spin character
  $\tau$ gives combined characters by addition modulo two. For
  $\tau=(1,1,1,1)$, there is exactly one periodic color iff $\tau$ lies
  in that plane. This is equivalent to $b_{\mu\nu}=d_\mu+d_\nu$
  for a nonconstant bit vector $d$, since changing binary plane basis
  preserves its wedge. The three independent triangle tests in
  `FlatClasses.cut` express the same criterion.
* Hence seven cuts modulo complementation have four zeros, and the other
  28 rank-two labels have none. With wraps $(I,J,1,1)$ every color
  retains an AP direction. With $(I,I,J,J)$ the third color cancels all
  four. The spin test would change with only temporal AP, as
  `spinSensitive` demonstrates. The remaining 28 labels have rank four,
  $h=1$, and admit no such flat representative. The A09 index input forces
  their massless vacuum to vanish even off the flat locus.

This argument follows F/`independent_volume/anchors.md` 16–29 for
the rank-two case. A coboundary changes the chosen sheet without changing
a corrected face when the links are transformed together. Fundamental
spectators must be pulled back. The [new deformation](deformation.md)
keeps the sheet fixed.
