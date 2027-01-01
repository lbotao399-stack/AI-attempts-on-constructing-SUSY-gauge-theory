# A linear test on the product before removal of boundaries

All formal conventions in this note use [Quantum-BPS-Ring at 86eeab2](https://github.com/lbotao399-stack/Quantum-BPS-Ring/tree/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift), in particular research/04-complex-and-products.md, the trace-dual rational engine, and the product kernel tables. Put $Q(h)=\sum h^iQ_i$ in **stored** rational units. The sign convention is $C_4=-C_{4,\mathrm{source}}$. The input is a scalar at weight $(6,6)$ with four ghosts. Call its part with $b$ even letters $P_b$. The symbol $b$ here counts letters, independent of the order of a formal series.

The original two-coordinate Cartan functional $f_2$ is applied after solving away two successive boundaries. We extend it to a functional on the original coefficient array,
\[
             F_h(P)= f_2(P_2)+h f_3(P_3)+h^2 f_4(P_4).
\]
The forms $f_b$ are rational and independent of $h$. This lets one use a product whose decomposition into loop orders is unknown. It also tests a finite numerical specialization of $h$.

**Claim.** $F_h Q(h)=0$ on the entire incoming scalar space. Indeed $Q_j$ lowers the number of even letters by $j$ and raises the ghost number by one. This follows by counting the fields in the cubic trees of the transformation, or directly from R/action.md (1). An incoming invariant with three ghosts has $b\le4$, since $2b+3\le12$. At $b=2$, the tree image has zero Cartan restriction because every term contains a Lie bracket. At $b=3,4$ the only equations are
\[
  f_3 Q_0=-f_2 Q_1,\qquad
  f_4 Q_0=-f_3 Q_1-f_2 Q_2.                        \tag{1}
\]
All other incoming components give zero by letter count. Scalar projection commutes with $Q(h)$ by equivariance. When applied to nonscalar data the test must include this projection.

The program solves (1) on full bases. It obtains the dimension of each invariant space by counting monomials in commuting jets and exterior positive ghost jets, taking two successive weight differences for colour and rotation. Each saved basis is checked for degree, absence of bare ghosts, canonical signs, rotation invariance, colour invariance via the bare-ghost part of $Q_0$, and exact linear independence. Equality of the rank with the character dimension certifies completeness. All equations are tested again on the original columns. Neither saved images nor saved ranks enter the solves. The rational rank of $Q_0$ on these two spaces is 19 out of 47 and 2 out of 5 respectively.

For the raw products the program takes the stored representatives and independently reassembles all terms of the products at orders zero, one and two using the portable forest routine. Orders above two have fewer than two even letters, hence contribute zero. The program compares the recomputed polynomials with the archived ones and evaluates the forms. This checks the product evaluation and incoming boundary annihilation. The closure of the full representatives and the all-orders primitive are separate inputs of the cited paper.

### A test for the physical comparison

Suppose on the grade of the output one has chosen a scalar-preserving cochain identification $G_\ell$ from the stored rational complex at $h_\ell\ne0$ to the reduced physical complex, allowing an overall nonzero differential factor. Use compatible input normalization. In these coordinates let $P^{\rm ph}_\ell$ denote the pullback of the physical product of two $X$ lifts after projection to $N=12$. It is a cocycle by the binary result. For nonvanishing it suffices to find even one such level where $F_{h_\ell}(P^{\rm ph}_\ell)\ne0$. A sufficient asymptotic test in the stated input normalization is
\[
 f_2(\Delta_2)+h_\ell f_3(\Delta_3)+h_\ell^2 f_4(\Delta_4)=o(|h_\ell|^2)
\]
for $\Delta=P^{\rm ph}_\ell-C_2\star C_2$. This permits arbitrary boundaries and large mutually cancelling changes of components. It requires no comparison of the remaining output coordinates. A near-identity change of basis with an unspecified $o(1)$ error does not give this bound. In particular no identification of the physical spherical product with a marked perturbative kernel follows from this finite calculation alone.


### Exact replay

Run from this directory, providing the pinned checkout of Quantum-BPS-Ring. The only required data outside this directory are listed below. The program reads no untrusted pickle globals other than the rational type accepted by the upstream restricted reader.

```sh
python3 -B detector.py /path/to/Quantum-BPS-Ring/nonperturbative-lift --output /tmp/recomputed.json
cmp detector.json /tmp/recomputed.json
```

Required files under that checkout's nonperturbative-lift directory are checks/su2_boundary.py, sources/engines/qengine.py, sources/all-loop/product_kernels/code/product_kernels.py, the two tables tree_charts_m1.json and tree_charts_m2.json under sources/all-loop/product_kernels/tables, and artifacts/nonperturbative-certificates.zip. Both archive members are SHA-256 checked in the script.

The table reports each contribution after factoring out $h^2$. The output file gives the 14 coefficients and canonical ordered words in the trace-dual basis.

| Product | $f_4$ on tree | $f_3$ on order one | $f_2$ on order two | Sum |
|---|---:|---:|---:|---:|
| $C_2\star C_2$ | $26/9$ | $0$ | $1/9$ | $3$ |
| $C_0\star C_{4,\mathrm{source}}$ | $-26/9$ | $4/3$ | $23/9$ | $1$ |
| $C_0\star C_4$ | $26/9$ | $-4/3$ | $-23/9$ | $-1$ |

The separate entries depend on the chosen extension of the functional. In particular the tree contribution in this table already carries $h^2$. It does not exhibit a nonzero classical square.
