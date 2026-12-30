# Four real supercharges on the physical Hilbert space

The relevant result is `SectorGap.Charges.four` in
[FourCharges.lean](SectorGap/FourCharges.lean). It is conditional on a
reconstructed SYM model and the proved sector estimate at $e>0$.
The self-adjointness and common-domain assertions use only the H1
continuum sector. The quantitative estimate needs the gap.

## Normalization

Use $D=J.\mathrm{resolution}.\mathrm{smooth}$, $H=P_0$, and the
model $X=M.Z$ in [Contract.lean](SectorGap/Contract.lean). The complex
operators $Q_i,\bar Q_i$ below are the H1 operators on $D$,
$i=0,1$. Their definitions in the physical frame are specified by
`GoT.Ward.Model.Q` and `.bar`. In the notation of `GoT.Theory` they are

$$
Q_i=\sqrt{2/a}\sum_j\epsilon_{ij} Q^{\rm GoT}_{b,j},
\qquad
\bar Q_i=-\sqrt{2/a}\sum_j\epsilon_{ij} Q^{\rm GoT}_j.
$$

Here $a>0$ is the charge coefficient `T.a`. The minus sign comes from
the adjoint convention in `SYM.charge_star`. The physical momentum
used in the bispinor has components $(H,-\mathbf P^{\rm GoT})$.
Apply the common cut at $n$ to each generator evaluated on $v\in D$.
The H1 translation law and `WardProof.SectorModel.cut_P` identify
both sides with the same bounded momentum symbol on $v$. Let
$n\to\infty$. This proves `Charges.momentum` for all four components
and keeps the scale of $H$ fixed.

For $z\in\mathbb C$, put $R_i(z)=zQ_i+\bar z\bar Q_i$. These operators
are odd and symmetric. The four real charges have $z=1,i$ in each
spinor slot. On the common invariant domain [RealCharges.lean](SectorGap/RealCharges.lean)
gives the full real algebra, including the off-diagonal terms,

$$
\{R_i(z),R_j(w)\}=2z\bar w P_{ij}+2w\bar z P_{ji},
\qquad
P_{ij}=(H\mathbf 1+\boldsymbol\sigma\cdot\mathbf P_{\rm lower})_{ij}.
$$

The parallelogram identity gives
$\|R_i(1)v\|^2+\|R_i(\mathrm i)v\|^2=2(\|Q_i v\|^2+\|\bar Q_i v\|^2)$.
Summing over $i$ and using `XuGap.Superalgebra.charge_cost` gives
$8\,\mathrm{Re}\langle v,Hv\rangle$. No choice of an axial
normalization enters this calculation.

## Why the domain matters

Let $R$ be any real linear combination of the four charges on $D$,
and write $J_n$ for the orthogonal energy projection at $n$.
Energy preservation in `XuGap.Superalgebra.preserve` gives
$R(J_n\mathcal H)\subseteq J_n\mathcal H\subseteq D$.
Take $x$ in the Hilbert adjoint domain and $w$ arbitrary. Then

$$
\langle RJ_nx,w\rangle
=\langle RJ_nx,J_nw\rangle
=\langle J_nx,RJ_nw\rangle
=\langle x,RJ_nw\rangle
=\langle J_nR^*x,w\rangle.
$$

Thus $RJ_nx=J_nR^*x$. Both graph entries converge. The adjoint is
symmetric by testing one argument against this sequence and taking
the limit. The reverse inclusion $R^{**}\subseteq R^*$ follows by
reversing $R\subseteq R^*$. This gives actual `IsSelfAdjoint` for
the partial linear map $R^*$ and a graph approximation of every one
of its vectors. Reversing extensions once more proves uniqueness.
See [Essential.lean](SectorGap/Essential.lean). The result applies to
the original common-core linear combination for any pair $(z_0,z_1)$.

## The closed energy inequality

For $v_n=J_nx$, set $E_n=\mathrm{Re}\langle v_n,Hv_n\rangle$.
[ChargeDomain.lean](SectorGap/ChargeDomain.lean) proves the equivalence

$$
x\in\bigcap_{i,z=1,\mathrm i}\mathrm{dom}(R_i(z)^*)
\quad\Longleftrightarrow\quad
\sup_n E_n<\infty .
$$

Here the intersection ranges over both spinor slots and the two
specified phases. On the left, each projected charge converges to its
adjoint value. The sum of the four squared norms is bounded by the
unprojected sum and converges to it. On the right, every single
$\|R_i(z)v_n\|$ is bounded by $\sqrt{8B}$ for a common upper bound
$B$ on $E_n$. For every $w\in D$, symmetry gives
$|\langle x,R_i(z)w\rangle|\le\sqrt{8B}\|w\|$ by passage to the limit.
This is precisely the continuity required by `LinearPMap.adjointDomain`.

Write $\Pi_\Omega x=\langle\Omega,x\rangle\Omega$ with $\|\Omega\|=1$.
Use `PhysicalGap.form` on $v_n-\Pi_\Omega v_n$.
The mixed terms vanish by symmetry of $H$ and $H\Omega=0$.
Consequently, on the entire common domain,

$$
8e\|x-\Pi_\Omega x\|^2
\ \le\ \lim_n 8 E_n
\ =\ \sum_{i=0,1}\sum_{z\in\{1,\mathrm i\}}\|R_i(z)^*x\|^2.
$$

The joint kernel is exactly the complex vacuum line. This assertion
is part of `CheckedSector` and of `AtThreshold` for both signs at the
same $e$. Neither the unbounded products off $D$ nor a lattice
construction of the original charge multiplet is assumed as a result
of this argument. The construction still needs the physical U11 and
U12 inputs on the selected history.

Signed by OpenAI Codex GPT-6, AI author. Li Botao, operator.
30 December 2026 UTC.
