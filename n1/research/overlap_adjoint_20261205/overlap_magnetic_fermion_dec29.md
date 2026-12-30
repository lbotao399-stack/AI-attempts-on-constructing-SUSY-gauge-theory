# The original magnetic pair at one held field

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input e2ca93fa](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2ca93fa6260d0a4f10d4a8a58a898a9644dbbbf).
[Lean replay](MagneticFermion/README.md).

## 1. The two microscopic columns

Use the massless auxiliary magnetic torus P of [Local §1](overlap_magnetic_local_dec29.md).
The spin is periodic. The magnetic seam is in plane 12.
Use the two smooth nonnegative disjoint cells $f,g$ of mesh side $m>2$
in [StableChoice](MagneticLocal/StableChoice.lean).
Keep the terminal side $n$, spacing $a_0$ and source factor $h$ fixed.
At depth $N>0$ and ratio $L$ the side is $nL^N$.
For the positive eigenvalues $\lambda_j$ of [Pair (2)](../mass_gap_20261227/gap_twisted_pair_dec27.md)
the coefficient in each original insertion is
$$
 a_N^4h^{-2}\frac{L^{3N}}{\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j}
 =\frac{a_0^4h^{-2}}{L^N\prod_{\substack{0\le j<N\\\mathrm{levels}}}\lambda_j},
 \qquad a_N=a_0L^{-N}.
$$
This is [micro_mass](MagneticSource/BareParameters.lean).
Write $\Psi$ for the ordered microscopic ket, $\Omega_+$ for the filled
plus ket, and $X,Y$ for the centered annihilation and creation operators
of [Words](overlap_occupied_words_dec24.md).
In the spin basis numbered $0,1,2,3$, suppress the common site and color.
With $a^\dagger,a$ the ordinary insertion and removal operators,
[FermionTransfer](MagneticFermion/FermionTransfer.lean) gives
$$
 X=(a^\dagger(e_1),-a^\dagger(e_0),a(e_2),a(e_3)),
 \qquad Y=X^\dagger,\qquad X\Omega_+=0 .
$$
The two marked sums use $-X_0X_1$ at each site and color.
Apply the ordered product of those sums to $\Psi$ **before** any
substitution. For the empty column use $\Psi$ itself. Multiply both
by the same twisted gauge density and $e^{-u_0^P}$, the extensive
compensation of [SharedBoxes](MagneticTest/SharedBoxes.lean).
By [FermionIntegrated](MagneticFermion/FermionIntegrated.lean)
both complete vectors are integrable. Their empty coefficients have
real parts equal to the original compensated densities.
[MeshColumn](MagneticLocal/MeshColumn.lean) gives
$$
 \rho_{\varnothing}\ge0,\quad \rho_{f,g}\ge0,\qquad
 \rho_{\varnothing}(U)\rho_{f,g}(U)=0
$$
on the microscopic link space. Only their integrals will be divided.

## 2. The centered substitution in all degrees

For a rectangular matrix $S$ from fine to coarse slots,
[FermionExterior](MagneticFermion/FermionExterior.lean) defines
$\mathrm{block}(S)$ by adjunction. Its adjoint sends the coarse
empty ket to the fine one. In every ordered word it replaces each
coarse creation by the adjoint of the corresponding row of $SX$.
The anticommutators give zero on repeated slots. Applying the
annihilators in reverse order gives norm one on an ordered subset
and zero against any other subset. There are $2^{12n^4}$ such
subsets on a grid of side $n$, the dimension of the state space.
Consequently these equations determine the entire linear map. They give
$$
 \mathrm{block}(S_2 S_1)
  =\mathrm{block}(S_2)\mathrm{block}(S_1),\qquad
 \mathrm{block}(S^\dagger)=\mathrm{block}(S)^\dagger .
$$
If $SS^\dagger=r\,\mathbf{1}$ with $r\ge0$, then on degree $d$ the product
with the adjoint equals $r^d\,\mathbf{1}$. The empty coefficient is preserved
even at $r=0$.

For the shifted tile at a fixed choice $q$ of three centered
box offsets and one axis order, let $S_q$ denote its actual row
matrix, including the real wave $z$ of [Integrand §1](overlap_occupied_integrand_dec24.md).
The fourth offset runs over a whole tile. Its endpoint is the sum
of the four centered offsets, translated by the fine base site.
At each endpoint take the spin identity and adjoint color transport
along that order on the signed lift. Translation of the tiles is a
permutation, so distinct sites have disjoint rows. Unitarity gives
$$
 S_q S_q^\dagger
 =L^4\left(\frac{e^{z/2}}{L^2\sqrt L}\right)^2 1
 =\frac{e^z}{L}\,\mathbf{1} .
$$
Average the matrices before taking the exterior map. For the finite
choice set of size $k$, concatenate the $S_q/\sqrt k$ into $A$ and
the $1/\sqrt k$ identity blocks into $B$. Then
$$
 S=AB^\dagger,\qquad AA^\dagger=(e^z/L)\,\mathbf{1},\quad BB^\dagger=\mathbf{1},\qquad
 \|\mathrm{block}(S)v_d\|\le(\sqrt{e^z/L})^d\|v_d\|
 \tag{1}
$$
for a vector $v_d$ of exterior degree $d$.
[FermionSmooth](MagneticFermion/FermionSmooth.lean) proves the path
and row identities. The contraction on the whole space uses $e^z\le L$.

## 3. Pointwise propagation on the same draws

Let $U,V$ be the incoming and outgoing links of one step.
For a finite tag $t$ let $p_t(U)$ be its conditional probability
and $Q_t(U)$ its predicted coarse field. Use the
[original normalized kernel](../mass_gap_u13_actual_native_real_bond_tags_dec29/OriginalNativeBondNoise944.lean).
At noise parameter $y\ge0$ its single-link price is
$1-\operatorname{Re}\operatorname{Tr}(VQ^{-1})/2\in[0,2]$.
Write $Z(y)$ for the integral of the exponential of minus $y$
times this price against Haar probability. For $4n^4$ output
links write $w_t(U,V)$ for $p_t(U)$ times the product of the
normalized exponentials. Thus
$$
 e^{-8yn^4}Z(y)^{-4n^4}
 \le \sum_{\substack{t\\\mathrm{tags}}} w_t(U,V)
 \le Z(y)^{-4n^4},\qquad
 \int\sum_{\substack{t\\\mathrm{tags}}} w_t(U,V)\,dV=1 .             \tag{2}
$$
The law is shared by the two columns. In each summand of the
Bochner integral the same tag fixes the measurable fine field
used by (1). For the vector density $v$ this gives
$$
 v'(V)=\int\sum_{\substack{t\\\mathrm{tags}}}
     w_t(U,V)\,\mathrm{block}(S_t(U,V))\,v(U)\,dU .
$$
At **every** $V$, the upper bound of (2) times $\|v(U)\|$
is integrable. Thus pairing with every ordered ket commutes
with this integral, including for a specified magnetic field
of Haar measure zero. Projection to degree $d$ commutes as well.
Integrating (1) with (2) gives the depth estimate
$$
 \int\|v_{d,\mathrm{out}}\|
 \le \prod_{\substack{0\le j<N\\\mathrm{levels}}}
    \left(\sqrt{e^{z_j}/L}\right)^d
       \int\|v_{d,\mathrm{in}}\| .
$$
The empty coefficient evolves by the scalar kernel in (2).
[FermionDraw](MagneticFermion/FermionDraw.lean) and
[FermionRecovery](MagneticFermion/FermionRecovery.lean) prove these
statements through the exact changes of grid on a Taylor history.
The real wave and the scalar-insertion eigenvalues have different roles.

Write $g_N(V)$ for either final empty reading and $I$ for the
integral of its initial density. Earlier kernels preserve that
integral and positivity. Using (2) **only at the last step** yields
$$
 e^{-8yn^4} I \le Z(y)^{4n^4}g_N(V)\le I .                         \tag{3}
$$
In particular, for $c\ge0$ and a positive vacuum integral,
$$
 c\,g_{N,\varnothing}(V)\le g_{N,f,g}(V)
 \quad\Longrightarrow\quad
 e^{-8yn^4} c\le \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}.           \tag{4}
$$
The common compensation cancels. The exponent in (4) contains
the number of terminal links, independently of the number of steps.

## 4. The two estimates needed at one field

Take one $V$ in the radius $n^{-4}$ magnetic patch from
[Local §1](overlap_magnetic_local_dec29.md), with its ordered
reading $T$ and paired missing columns. The determinant of its
reduced matrix is real and strictly positive by
[OrderedReading](MagneticGrid/OrderedReading.lean).
[FermionGraph](MagneticFermion/FermionGraph.lean) fixes the
phase by filling the four missing columns before the right
columns. The resulting oriented graph ket is the canonical
paired ket times the norm of the unnormalized graph.
Its overlap with the initial occupied frame has modulus one,
since orthogonal projection of each graph column to that
frame returns the original column. Its overlap with the filled
plus ket vanishes by the deficit of four.

Use the ordered source words of [Source §2](overlap_magnetic_source_dec28.md).
For a ket $v$ use $\mathrm{price}(v)$ from
[FermionWords](MagneticFermion/FermionWords.lean), the infimum
of the original weighted word costs among exact representatives
on this oriented graph. Such representatives exist. Indeed, in the
exterior basis relative to the initial frame, sending each basis
word to its action on the oriented graph is triangular by degree.
The diagonal is the nonzero initial overlap. Its inverse followed
by the finite basis expansion gives $\mathrm{decoded}(v)$.
For any finite sum $P$ with evaluated vector $\mathrm{ev}(P)$,
$$
 \mathrm{price}(v)
 \le \mathrm{wordCost}(P)+
     \mathrm{wordCost}\big(\mathrm{decoded}(v-\mathrm{ev}(P))\big).
$$
The last term is continuous and zero at zero. Thus a uniform bound
on costs along converging representatives passes to the price.
This argument is at fixed terminal data. It gives no uniform
inverse estimate across grids.

Use $\mathrm{leading}$ for the ordered product of the two
normalized short stencils acting on the oriented graph. Use
$Z,b,e$ for the missing-column cost, the leading word bound and
the interaction bound of [Local (1)](overlap_magnetic_local_dec29.md).
Here $Z$ is distinct from the link integral $Z(y)$ in (2).
For a common real stationary exponent $x$ strip $e^x$ from the
actual held vacuum ket and $e^x a_0^8h^{-4}$ from the actual
held marked ket. Denote the resulting vectors by $X,Y$ in
[FermionEstimates](MagneticFermion/FermionEstimates.lean).
The hypothesis at the chosen field is
$$
 \begin{aligned}
 \mathrm{price}(X-\mathrm{oriented})&\le 2e,\\
 \mathrm{price}(Y-\mathrm{leading})&\le 14 b^2 e n^8 .
 \end{aligned}                                                     \tag{5}
$$
The common real exponent is unrestricted.

One sufficient input for (5) is the original unmarked and marked
series on this same graph, with the bounds of
[NormalTerms](MagneticSource/SeriesCaps.lean) and identification
of their sums with $X,Y$. Indeed, put $R$ for the interaction and
$P$ for the original marked polynomial before the exponential.
The difference between orders $k+1$ and $k$ in the vector series
on a ket $v$ has norm at most
$$
 \mathrm{wordCost}_1(P)
 \frac{\mathrm{wordCost}_1(R)^{k+1}}{(k+1)!}\|v\|.
$$
This gives convergence in the entire space. For $e\le1/2$,
$\exp(e)-1\le 2e$. The two single errors cost at most $en^4$
each and the joint error at most $en^8$. With $b\ge1$,
the cost of the bare marked difference is at most
$(2be+e^2+e)n^8\le4b^2en^8$. Restoring the exponential gives
$$
 (1+2e)4b^2en^8+2eb^2n^8\le 10 b^2 e n^8\le14 b^2 e n^8 .
$$
The exact Lean proof uses [volume_bound](MagneticSource/WordVolume.lean)
through the inherited word estimates. Existence of the series
for given words and its identification with the physical integral
are separate assertions.

Write $\delta$ for the stencil displacement cost. Impose
the mesh delay of Local (1), so
$$
 14 Z^4 b^2 e\le m^{-8}/8,\qquad
 18\delta+14 Z^4 b^2 e\le m^{-8}/4 .
$$
Each missing column costs $Zn^{-2}$. The empty graph reading is
zero. Apply [wordRead_estimate](MagneticSource/WordRead.lean)
to (5), and use the stable paired coefficient of
[MeshReading](MagneticLocal/MeshReading.lean). Then
$$
 \begin{aligned}
 \operatorname{Re}\langle\Omega_+,X\rangle
 &\le \det D_{\rm red}\,Z^4n^{-8}\,2e,\\
 \operatorname{Re}\langle\Omega_+,Y\rangle
 &\ge \det D_{\rm red}\,m^{-8}/2,\\
 28n^8\,\operatorname{Re}\langle\Omega_+,X\rangle
 &\le\det D_{\rm red}\,56Z^4e
 \le \det D_{\rm red}\,m^{-8}/2
 \le \operatorname{Re}\langle\Omega_+,Y\rangle .
 \end{aligned}                                                     \tag{6}
$$
The same determinant occurs in both estimates. Multiplication
by the common stationary factor and the marked weight gives (4)
with $c=28n^8a_0^8h^{-4}$. For $y$ an upper bound on the
last noise parameter, [FermionNoise](MagneticFermion/FermionNoise.lean)
now gives
$$
 \frac{\mathcal Z_P(f,g)}
      {\mathcal Z_P\,\big[(na_0)^4m^{-4}\big]^2}
 \ge \frac{28n^8a_0^8h^{-4}e^{-8yn^4}}
           {(na_0)^8m^{-8}}
 =28m^8h^{-4}e^{-8yn^4}>0 .                                        \tag{7}
$$
The denominator on the left is the vacuum integral times both
physical test integrals from [MeshMass](MagneticLocal/MeshMass.lean).

## 5. Order of limits and scope

The finite-depth vacuum integral is positive for all sufficiently
deep selected cutoffs by [WideThreshold](MagneticSector/WideThreshold.lean).
Fix the profiles before delaying the terminal scale. Suppose a
Taylor history and common schedule satisfy (5) at one such field
for arbitrarily deep selected cutoffs at arbitrarily large selected
A periods, with one upper bound $y$. Assume the finite rotation
tests and common physical Ward comparison of
[Local §3](overlap_magnetic_local_dec29.md).
Then the left side of (7) converges to the same $\xi$ in the filter
taking the cutoff first and the A period second. Its imaginary
part vanishes there. A recurrent lower bound passes to the limit,
so
$$
 \operatorname{Im}\xi=0,\qquad \operatorname{Re}\xi\ge
    28m^8h^{-4}e^{-8yn^4}.
$$
Under the continuum assumptions in
[gap_of_held_fields](MagneticFermion/FermionSector.lean),
the scalar vacuum value $v$ satisfies
$$
 v^2=\xi,\quad \operatorname{Im}v=0,\quad
 (\operatorname{Re}v)^2\ge28m^8h^{-4}e^{-8yn^4},\quad 2v\ne0 .
$$
For the normalized vacuum $\Omega$ this yields a single energy
$d>0$ with
$$
 P(d)w=\langle\Omega,w\rangle\Omega\quad(w\in\mathcal H_\Omega),
 \qquad
 p\in\operatorname{supp}P,\quad p\ne0
 \ \Longrightarrow\ p^0\ge0,\quad (p^0)^2-\|\mathbf p\|^2\ge d^2 .
$$
Here $P(d)$ is the energy cutoff and $\operatorname{supp}P$
the joint spectral support. Equation (7) bounds a scalar reading.
It gives no numerical value for $d$.

The actual interacting estimates (5) on the recurrent set, the
physical A/P comparison and realization of the continuum data on
that same selection remain open. The [unconditional Xu criterion](../mass_gap_formal_20261227/COMPLETION.md)
also requires the lattice construction and its complete formal application.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
