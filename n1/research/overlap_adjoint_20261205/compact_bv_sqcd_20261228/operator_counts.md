# Spin, flavor and the free field equations

[operator_counts.py](operator_counts.py) resolves the local fields of [Jets](jets.md) into representations of $\operatorname{Spin}(4)=SU(2)_+\times SU(2)_-$. It takes products of compact simple Lie algebras, additional abelian charges and arbitrary finite sums of chiral multiplets. It can project on nonabelian flavor singlets as well. It includes two separate reductions. The first gives local fields on solutions of the massless linear equations. The second gives independent integrated densities off shell, modulo derivatives of **gauge-invariant** expressions. These answer different questions.

## 1. Usage

```sh
python3 -I -B operator_counts.py --pure E8 --through 6 --free --dimensions
python3 -I -B operator_counts.py --pure A2,G2 --through 5 --mod-derivatives
python3 -I -B operator_counts.py --sqcd 3 3 --scalars --neutral --mod-derivatives
python3 -I -B operator_counts.py --sqcd 2 2 --flavor enhanced --scalars --neutral --mod-derivatives
python3 -I -B check_operator_counts.py
```

The default SQCD projection takes the singlet of $SU(N_c)\times SU(f)_L\times SU(f)_R$ and lists the charges $(R,B)$. For $f=1$ the last two factors are absent. With `--flavor none` all flavor components are counted. With `--flavor enhanced` in two colors we project on $SU(2f)$ including the baryon generator. The switches `--neutral` and `--scalars` require exact zero of each listed charge and spins $(0,0)$ respectively. The switch `--dimensions` sums full representation dimensions at each weight. Without it the output counts **multiplicities** and both spins are printed doubled. The identity is included once. The pure charge is formal, so to select the physical discrete symmetry one must instead require divisibility by $2h^\vee$.

For example the following uses two gauge factors and a bifundamental pair. Use Python in the directory of the script.

```python
from runpy import run_path
Operators = run_path("operator_counts.py")["Operators"]
model = Operators(["A2", "A2"], through=4, charges=("R", "B"))
model.vector(0).vector(1)
model.chiral(((1, 0), (0, 1)), (0, 1))
model.chiral(((0, 1), (1, 0)), (0, -1))
data = model.series(mod_derivatives=True)
print({w: n for (w, q, spins), n in data.items() if not any(q+spins)})
```

A `chiral` entry includes the conjugate variables of that field. Its conjugate superfield as an additional matter species requires a separate entry. Specify the scalar charges as integers or fractions, putting $R$ first. Use `vector()` for a $U(1)$ multiplet, allocate a charge coordinate to the gauge charge of matter and retain only charge zero. A free photon admits a single invariant curvature and disables the derivative quotient. One can include a gauge-neutral chiral singlet by taking all labels and gauge charges to be zero. On a central quotient use only representations that descend to that quotient. The calculation is of polynomials for the connected group. A disconnected action needs its own additional invariant projection. It does not test cancellation of gauge anomalies or the existence of a nonperturbative regulator for the chosen chiral content.

## 2. Method

Use twice-spin labels $(a,b)$. At degree $j$ the homogeneous polynomials $P_j$ in four arguments have components $(j-2s,j-2s)$ for $0\le s\le\lfloor j/2\rfloor$. This follows by decomposing into harmonic polynomials and powers of the squared radius. The harmonic part is the separately symmetric spinor tensor of rank $(j,j)$, since any antisymmetric contraction is a trace. Counting the dimensions gives $(j+1)^2$. Off shell here means **before imposing field equations**, with auxiliary and ghost variables already omitted.

| Jet | Ordinary component representation | Representation on free solutions |
|---|---|---|
| scalar | $P_j$ | $(j,j)$ |
| positive Weyl | $(1,0)\otimes P_j$ | $(j+1,j)$ |
| negative Weyl | $(0,1)\otimes P_j$ | $(j,j+1)$ |
| radial linear curvature | $(1,1)\otimes P_{j+1}-P_{j+2}$ | $(j+2,j)+(j,j+2)$ |

The subtraction on curvature is surjectivity of radial contraction on one-forms of polynomial degree $j+1$, the vector potentials at that order. For the last column the scalar trace vanishes. For a Weyl spinor the contraction of a derivative index with the undotted or dotted spinor vanishes by its equation. For a self-dual or anti-self-dual Maxwell field, the two first-order equations combine into vanishing of the divergence in that duality, killing the corresponding contraction with either symmetric spinor index of the curvature. In each case derivative traces vanish by the Laplace equation. This leaves the indicated separately symmetric tensors and every such tensor satisfies the equations. These are all homogeneous solutions. They are spanned also by null plane wave Taylor terms. Indeed on a complex null covector $p=u\otimes v$ use the powers of $u,v$ for the two symmetric strings. Polarization spans the full symmetric tensors. The positive-energy real Minkowski cone is Zariski dense in its complexification by analytic continuation in a smooth chart. Thus restriction to the physical plane waves gives the same polynomial relations. The possible spinor reality conditions on physical states do not identify the two complex spaces of jet variables.

For a scalar of charge $(r,B,\ldots)$ the plus matter spinor has charge $(r-1,B,\ldots)$ and the two conjugate rows use the negatives of these charges with dual representations. A vector multiplet takes its two chiralities in the adjoint with charges $\pm1$. The recurrence [Jets (1)](jets.md#2-exact-calculation) works in the product representation ring. On a spin factor with twice-spin $a$, multiplying by the $p$-th Adams character of $b$ amounts to adding $p\mu$ to $a+1$ for $\mu=-b,-b+2,\ldots,b$ and folding with the sign about zero. A zero term has zero alternating numerator. The remaining factors use the full weight multiplicities of Jets, with trivial factors skipped. The program discards nonsinglets at level $n$ only if even the lightest further letter would exceed the requested degree, so the induction is exact. For a final ordinary tensor product the trivial multiplicity is the duality test. All divisions, signs and charge equalities are exact.

On eliminating free equations one restricts the independent variables to the linear subspace in the table. The kernel is generated by the linear equations even for Grassmann variables, by choosing bases adapted to that subspace and looking at monomials with an excluded coordinate. Taking invariants under a compact group is exact. In particular an invariant in the ideal has an expression with equivariant multipliers, obtained by averaging any such expression. In the free vacuum the remaining Wick polynomials are independent beside separated fields, modulo the identity. For if a combination has zero separated matrix elements, pairing with its time reflection gives the zero vacuum vector at positive times. Its homogeneous particle components can be tested on arbitrary polarized multiparticle plane waves, since the tensor is already invariant. Vary the positive momenta independently and separate homogeneous jet degrees. The spanning property just proved forces every remaining coefficient to vanish. This is the arbitrary-color version of [Field equations, Lemma 1](../overlap_schedule_field_equations_dec26.md). Profile-derivative copies there are first replaced by the corresponding derivatives of the field.

For the independent integrated densities in the ordinary column apply [the Koszul proof](simple_columns.md#4-derivatives-and-invariant-tensors). The proof works with chiral multiplets because their unrestricted jets are free factors for the derivative module, including single invariant scalar jets if present. For any number of simple factors there is no invariant single curvature. Apply the resulting character multiplication to the **positive** weights and add back the identity. With $z$ in half-units the multiplying character is
$$
      1-z^2(1,1)+z^4\big((2,0)+(0,2)\big)-z^6(1,1)+z^8 .
$$
These are the alternating exterior powers of the four translations. This step must precede selection of the spin scalars. A divergence can be a scalar even when its parent is a vector. The same procedure after imposing the field equations would discard possible positive homology, for example from conserved currents. The program disallows that combination.

## 3. Exact pure examples

The numbers below are full component counts. In each pair the first entry is before equations, the second on the free solutions. The total derivative quotient is **not** applied in this table.

| Algebra tested | $4$ | $9/2$ | $5$ | $11/2$ | $6$ |
|---|---:|---:|---:|---:|---:|
| $A_1$ | 85 / 69 | 196 / 156 | 460 / 318 | 960 / 636 | 2065 / 1253 |
| $A_2$ | 85 / 69 | 200 / 160 | 496 / 354 | 1140 / 792 | 2690 / 1758 |
| $A_3,A_4,A_6$ | 85 / 69 | 200 / 160 | 496 / 354 | 1140 / 792 | 2691 / 1759 |
| $B_2,B_3,B_4,C_2,C_3,C_5,D_5,D_6$ | 85 / 69 | 196 / 156 | 460 / 318 | 960 / 636 | 2086 / 1274 |
| $D_4$ | 85 / 69 | 196 / 156 | 460 / 318 | 960 / 636 | 2087 / 1275 |
| $G_2,F_4,E_6,E_7,E_8$ | 85 / 69 | 196 / 156 | 460 / 318 | 960 / 636 | 2085 / 1273 |

The two lowest nonconstant dimensions are $6/6$ components at weight three and $24/24$ at $7/2$ for every simple algebra. For $A_2$ the extra equation count first differs from $A_1$ by 24 at $11/2$. A calculation retaining the symmetric tensor only for classification of the *lowest* currents could miss this difference in the full source list.

[The tests](check_operator_counts.py) compare the unrestricted weights with the independent spin-summed recursion, verify the first derivative quotient coefficients by convolution, compare two independent gauge factors to multiplication of their Hilbert series and check flavor projections and [the SQCD quartic](sqcd_operators.md) on exact complex matrices. The table is a dimension computation. Its use for interacting separated fields requires control of short distances and the lattice equations in that theory.
