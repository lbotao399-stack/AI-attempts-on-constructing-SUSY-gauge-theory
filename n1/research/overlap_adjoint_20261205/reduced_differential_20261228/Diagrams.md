# Four integer minors from invariant contractions

This gives a short certificate for the finite calculation in [First, §5](First.md#5-a-direct-test-on-the-single-target-space). It uses 61 specified input polynomials and 61 specified output coordinates across four blocks. In particular no computation of a basis for the source or target invariant subspaces is needed.

## 1. An upper bound by characters

Use $r$ odd letters and $h$ even letters in the notation of (1). In this calculation the differential preserves $h$. In the middle term $N=14$, $r=8$, $0\le h\le3$. Track two doubled Cartan weights $i,j$ and the excess $N-r$. For each derivative order $d$, second-direction count $b$ and color weight $u\in\{-2,0,2\}$ multiply by the following factors, truncating to odd count eight and excess six,
$$
 \prod_{d\ge1,b,u}(1+X t^{d-1}z^u w^{d-2b})
 \prod_{d\ge0,b,u}(1-Yt^{d+2}z^u w^{d-2b})^{-1},
 \qquad 0\le b\le d.
$$
There are no odd orders above seven or even orders above four in the truncation. Let $m_{ij}$ denote the coefficient of $X^8Y^h t^6z^i w^j$. Each irreducible of a rank-one spin group contributes one at weight zero precisely for integral spin, and one at weight two for positive integral spin. Subtract for both groups. The dimension $s_h=m_{00}-m_{20}-m_{02}+m_{22}$ is computed by `weights` in the [checker](diagrams.py).

| $h$ | $m_{00}$ | $m_{20}$ | $m_{02}$ | $m_{22}$ | $s_h$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 4228 | 3688 | 3800 | 3306 | 46 |
| 1 | 975 | 851 | 822 | 713 | 15 |
| 2 | 16 | 14 | 12 | 10 | 0 |
| 3 | 0 | 0 | 0 | 0 | 0 |

## 2. Columns and rows

For the two nonzero cases use Cartesian colors with $[e_i,e_{i+1}]=e_{i+2}$ cyclically modulo three. Number $r+h$ slots from zero, with the odd ones first. When the count is odd, contract the first three colors by the alternating tensor $\epsilon_{012}=1$. Pair the remaining colors in consecutive dots. For an even count just use consecutive dots.

Read a graph string in pairs of digits. An edge $ij$ inserts the operator
$$
       p_{i,1}p_{j,2}-p_{i,2}p_{j,1}
$$
on the two slots. Use all factors before setting the jet origins to zero. These are **ordinary** derivative jets. Every odd slot occurs and the number of edges is $7-h$. Thus the input has weight $N=14$ and both color and spin contractions are invariant. In particular the digit string is a complete specification of the polynomial. Its expansion can be done by accumulating the second-direction exponents of the slots. A principal benefit is that no projection denominators occur.

A monomial at output is recorded by the bit mask $x$ of its odd letters and the index $y$ of its even letter, or $y=-1$ in its absence. The index of a jet with derivative counts $a,b$, $d=a+b$, color $u=0,1,2$, is
$$
              k=3\big(d(d+1)/2+b\big)+u .
$$
An odd letter contributes $2^k$ to the mask. Increasing order of $k$ fixes the exterior convention. Every line of `WITNESSES` has five fields $r,h$, graph, $x,y$. Within each block take all the graphs as columns and all the output monomials as rows, forming a square matrix of coefficients after applying $\delta$.

## 3. Differential and determinants

For an odd input of color $u$ the coordinate of (2) is the product of colors $u+1,u+2$ in that order. The second term in the alternating bracket is equal to the first after exchanging the odd letters and derivative allocation, canceling the half. For an even input take the difference of those two color orders with the new odd letter first. Use the product of the two binomial coefficients for splitting the two derivative counts. Omit an odd letter with zero derivatives. This explains `splits`. The odd derivation crosses the odd slots before the changed letter. Moving both newly inserted odd letters to the end crosses each subsequent odd slot twice. Sorting them back contributes one sign for their mutual inversion and one for each greater surviving letter. For an even split only the new odd letter has to be moved back. Repeated odd letters vanish.

Two color rotations and a third spanning their bracket, as well as both elementary spin transformations, are tested on **every input and output**. The code also tests the square on each allowed individual letter and on the 61 selected inputs. Algebraically equivariance follows from invariance of the color bracket and the derivative product rule. The square follows from Jacobi as in §1 of First.

Fraction-free elimination with exact divisibility checks gives the following [signed determinants](diagrams.txt).

| $h$ | Arrow on odd count | Size | Determinant |
|---:|---|---:|---:|
| 0 | $7\to8$ | 36 | $-2108340885874802688000$ |
| 0 | $8\to9$ | 10 | $65536000$ |
| 1 | $7\to8$ | 14 | $-60467200$ |
| 1 | $8\to9$ | 1 | $8$ |

The row coordinates are unrestricted monomials. Their independence on the selected images implies independence in the invariant subspace because the selected columns and their images are invariant. For each $h$ the sum of the two lower bounds is $s_h$. Consecutive arrows compose to zero, so equality holds in both ranks and the middle cohomology vanishes. The certificate tests a singular perturbation of each minor as a negative control. Any search choices used to find the graphs can be discarded. The checker uses just the displayed encoding and the fixed strings.
