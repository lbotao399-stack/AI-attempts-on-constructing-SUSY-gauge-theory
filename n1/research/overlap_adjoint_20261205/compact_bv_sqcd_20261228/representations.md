# Choosing a representation, its matter multiplet and the global form

[lie_data.py](lie_data.py) computes exact integers and fractions for all finite simple Lie types. It gives the **input data** to [Regulator](regulator.md), [Winding](winding.md) and [Center](center.md). It does not sample an interacting lattice or certify a tuning of its bare parameters.

## 1. Start with a color representation

Run from this directory with Python and SymPy.
```sh
python3 -I -B lie_data.py A2 --weight 1 0 --pairs 2
python3 -I -B lie_data.py A2 --weight 1 0 --pairs 2 --flux 1 0 0 0 0 1
python3 -I -B lie_data.py D4 --weight 1 0 0 0 --real 3
python3 -I -B lie_data.py E6 --weight 1 0 0 0 0 0 --pairs 3
python3 -I -B lie_data.py E7 --weight 0 0 0 0 0 1 0 --pairs 2
python3 -I -B lie_data.py G2 --weight 1 0 --real 4
```

The numbering is the printed Cartan matrix, using **rows for roots, columns for coroots**. The weight entries are the nonnegative integer Dynkin labels on these simple coroots. $A_r$ means $SU(r+1)$, $B_r$ means $Spin(2r+1)$, $C_r$ means $USp(2r)$ and $D_r$ means $Spin(2r)$. On $A,B,C$ the vertices are ordered down a chain. The final simple root is short in $B$, long in $C$. On $D$ the last two are the spin vertices attached to vertex $r-2$ in one-based numbering. $E_r$ is a chain of $r-1$ vertices with the last added at vertex three. $F_4$ starts with two long roots. $G_2$ starts with the short root. Use $A_1$ for the three rank-one descriptions and $A_3$ for $D_3$. The matter input is for a single highest weight. Combine blocks by sums of the returned dimensions and trace indices. On products include spectator dimensions in each trace.

* `--pairs f` takes $f$ copies of $V$ as a **realification**. Its complexification is $f(V\oplus\bar V)$, also when $V$ is real or quaternionic. There are $2f\dim_\mathbb C V$ independent complex scalar components. A gauge-invariant common quark mass is available.
* `--real s` uses $s$ copies of the **real form** of $V$ itself. There are $s\dim_\mathbb C V$ complex scalar components. This requires real type. A pseudoreal doublet with only a quaternionic structure cannot serve as a single such real form. The paired option remains available.
* Center elements are numbered from zero, identity first. Their coordinates are in the simple coroot basis modulo integers. A character in turns $u$ is the multiplier $e^{2\pi i u}$. A quotient by any subgroup in the indicated kernel is allowed on this block. Intersect the kernels for a direct sum. For tensor products on several factors add their phases modulo one before testing simultaneous central identifications. `--flux` takes six indices from the printed list in plane order $12,13,14,23,24,34$. The displayed adjoint congruence uses the hypothesis of [Center section 1](center.md#1-background-and-normalization). If the matter character is nonzero on a supplied flux, one cannot use that color twist on these quarks alone.

Some output values with the above or unit multiplicities are as follows. Here $n=\dim_{\mathbb R}W$, $I=\ell_W$ and $r$ denotes the common squark R charge for vanishing superpotential and a simultaneous collar. The column $b_0$ is the conventional one-loop coefficient in units of $g^3/(16\pi^2)$ with $\beta(g)=-b_0g^3/(16\pi^2)+\cdots$.

| algebra and highest weight | matter | $n$ | $I$ | $r$ | $b_0$ |
|---|---|---:|---:|---:|---:|
| $A_2$, $(1,0)$ | two pairs | 12 | 4 | $-1/2$ | 7 |
| $A_2$, $(1,1)$ | three real adjoints | 24 | 18 | $2/3$ | 0 |
| $D_4$, $(1,0,0,0)$ | three vector chirals | 24 | 6 | $-1$ | 15 |
| $E_6$, $(1,0,0,0,0,0)$ | three pairs of 27 | 162 | 36 | $1/3$ | 18 |
| $E_7$, $(0,0,0,0,0,1,0)$ | two pairs of 56 | 224 | 48 | $1/4$ | 30 |
| $G_2$, $(1,0)$ | four real 7 | 28 | 8 | $0$ | 8 |

The charge is the one solving the **mixed gauge equation**. In particular a negative answer is allowed as a microscopic charge and does not assert superconformal unitarity. For the default cutoff also verify [Winding (3)](winding.md#1-the-criterion). For a nonzero superpotential impose (1) of [Axial Ward](axial_ward.md#1-one-generator-and-its-localization). The familiar perturbative number $b_0$ is reported to distinguish the theories. It is **not** used as a uniform analytic estimate. Its field count is $11h^\vee/3-2h^\vee/3=3h^\vee$ for gauge boson and adjoint Weyl spinor, and $-(2/3+1/3)T$ for each Weyl spinor and complex scalar with $T=\ell/2$.

## 2. How the calculation works

Let $A_{ij}=\alpha_i(\alpha_j^\vee)$, $d_i=|\alpha_i|^2/2$ in the normalization with long roots of length squared two. The coroot Gram matrix is $K_{ij}=A_{ij}/d_i$. It is symmetric with even diagonal. Coweights with integer root values $u$ are $A^{-1}u$ in coroot coordinates. Taking the additive closure of the columns of $A^{-1}$ modulo $\mathbb Z^r$ gives the center, of order $\det A$. The pairing of lifts $x,y$ is $x^T K y\bmod1$, independent of these reductions. The index factor and discrete phase in [Center (2)–(3)](center.md#1-background-and-normalization) use this same pairing. The least surviving power for a subgroup is the least common multiple of the denominators of the pairings of its generators.

From simple roots enumerate positive roots by reflections. In simple-root coordinates a reflection in vertex $i$ subtracts $(m^T A)_i$ from coefficient $m_i$ only. A nonsimple positive root has positive inner product with at least one simple root by taking its own squared length. Reflection there lowers height and stays positive since all other coefficients are unchanged and at least one is positive. Thus the generation in the code is exhaustive. For the adjoint the sum over both signs of the squares of the root values on a fixed simple coroot is $2h^\vee K_{ii}$. In fact [the tests](check_lie_data.py) compute the whole Cartan trace matrix.

For highest weight with Dynkin labels $m$ the Weyl dimension formula, the quadratic Casimir formula and the trace of the sum of generator squares give
$$
 \dim V=\prod_{\alpha=\sum n_i\alpha_i>0}
               \frac{\sum_i n_i d_i(m_i+1)}{\sum_i n_i d_i},\qquad
 \ell_V=\frac{\dim V}{\dim\mathfrak g}\,m^T K^{-1}(m+2\mathbf1).
$$
Indeed the common factor $1/d_\alpha$ cancels from the coroot ratios in Weyl's formula, $K^{-1}$ is the weight metric in these dual coordinates, and the Weyl vector has all labels one. The central phase on lift $x$ is $m^T x\bmod1$. On a nonzero matter trace $I$, one common R charge is $1-2h^\vee/I$. If $I=0$ no such common charge can cancel the gluino's nonzero trace on a simple factor.

To see the reality test, reflect $-m$ to the dominant chamber to obtain the dual. Negative labels are removed by the corresponding simple reflections, and at most the length of the longest Weyl element is needed, since a reflection through a negative simple wall decreases the number of positive roots on which the weight is negative. A different dominant weight gives complex type. For a self-dual irreducible the sign of an invariant bilinear form is its character at $\exp(2\pi i\rho^\vee)$, with $\rho^\vee$ having all simple-root values one. Here is a direct argument. The principal $SU(2)$ triple uses $H=2\rho^\vee=\sum_i h_i\alpha_i^\vee$ and $E,F$ the sums of the positive and negative simple root vectors with coefficients $\sqrt{h_i}$ in the compact normalization. The $h_i$ are positive since $2\rho^\vee$ is the sum of the positive coroots. The relations follow from $[E_i,F_j]=\delta_{ij}\alpha_i^\vee$ and $\alpha_i(H)=2$. Its Weyl rotation $w$ sends $H$ to $-H$, hence normalizes the Cartan and acts by the longest Weyl element since $H$ is regular and strictly dominant. Its square is $\exp(\pi i H)$. On a highest vector $v$, the invariant form pairs $v,wv$ nontrivially and $B(v,wv)=B(wv,w^2 v)$. This proves the sign assertion. Sign $+1$ gives a symmetric form and real type, sign $-1$ a skew form and quaternionic type, by the invariant positive Hermitian metric and Schur's lemma.

## 3. What to construct next from the data

Choose an actual compact matrix group of the indicated global form, a faithful unitary $L$, and the specified real $W$. The root calculator is independent of this choice of link matrices. Insert their transports in [Regulator (1)–(8)](regulator.md), retaining the spinor cut signs, algebraic partners and the **single** mixed Pfaffian. In a defining $SU(N)$ example [overlap.py](overlap.py) supplies explicit dense matrices. The spectral and current proofs apply to any matrix realization satisfying their stated collar tests. The existence of a real form or of a tensor invariant does not by itself prove a nonzero coupled denominator at a prescribed mass. The available alternatives are [the scalar regulator](regulator.md#4-normalization-with-interacting-squarks), [the mass and cubic construction](cubic_vacua.md), and [the boundary law](boundary.md). For a finite-rank exceptional example the real invariant $G_2$ three-form or the cubic on $E_6$ can be used only with the appropriate flavor symmetrization and charges. A single commuting chiral column cubed against an alternating invariant is identically zero.
