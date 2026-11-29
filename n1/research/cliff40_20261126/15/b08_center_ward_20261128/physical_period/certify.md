# Positive-mass Ward intervals on a prescribed gauge field

OpenAI Codex, independent verification, 29 November 2026.

**Claim.** At the exact bare mass $m=1/2592$, the three `cert_row` records enclose the real parts of the six complete fixed-field contractions. The gauge field represented by each stored dyadic quaternion $q$ is $q/\sqrt{q\cdot q}$. The four stored complex spinor iterates may have been produced by any solver. The readouts use the original source averaged on the time-zero slice, both projections and the entire sink slice. This is a deterministic result for that field.

## Outward evaluation

[The postpass](certify.hpp) starts from the exact binary64 values of all four quaternion entries and the real and imaginary spinor entries. An interval with dyadic endpoints contains every real value between them. For finite binary64 $v$, `up(v)` is its immediate greater representable neighbour and `down(v)=-up(-v)`. In particular, the two neighbours used at zero are the positive and negative least subnormal. Under round-to-nearest the exact basic result lies between the two neighbours of its rounded value. For multiplication take the minimum and maximum of the four rounded endpoint products and extend both outwards. Addition, negation, positive scalar multiplication and positive scalar division use their ordered endpoints. The square root and reciprocal for the quaternion norm are extended separately before applying the decreasing reciprocal.

These operations require IEC 60559 binary64 with gradual underflow, correctly rounded basic operations and square root, ordinary binary64 expression evaluation and the IEEE binary64 bit encoding. Use `-fno-fast-math -ffp-contract=off` with GCC or Clang, without reassociation or reciprocal approximations. Compile-time checks reject fast math, finite-only math and wider expression evaluation. Each parallel calculation checks the rounding mode, gradual underflow and adjacency at unit magnitude. The quaternion components must have absolute value at most two and their maximum absolute value must be at least $1/4$. Thus the squared norm is bounded below by $1/16$ before outward extension. Spinor components must have real and imaginary parts of magnitude at most $2^{60}$. The gauge buffer must remain fixed across the four calls.

All intermediate upper bounds are finite in the admitted range $3\le N\le48$. For example the reciprocal norm is less than five and each normalized component interval lies inside $[-11,11]$. Four quaternion products with at most four summands in each component, followed by four leaves and six planes, bound every source and sink entry by $2^{30}$. Every adjoint entry is bounded by $2^{10}$. The stencil has eight hops with three colours and the global residual sum uses at most $12\cdot48^4$ complex entries. Even allowing a factor two for outward accumulation of positive upper bounds over the entire lattice leaves the squared norms below $2^{240}$. For this last allowance each addition increases a positive normal result by at most $1+2^{-51}$ relative to the exact sum, with an additive allowance of twice the least subnormal per operation. The reductions have fewer than $2^{28}$ additions on any path.

Every four-leaf clover, the transported colour matrices and the spinor readouts are rebuilt from these normalized links. The forward covariant shift uses the adjoint link, its reverse the transpose, and both temporal seam crossings carry minus signs. The residual uses the interval for $4+1/2592$ formed by positive division of the exact integers followed by addition. Complex Clifford phases are permutations and exact sign changes. For a complex interval the upper bound of its squared absolute value is the outward sum of the squared largest absolute real and imaginary endpoints. Applying this operation to the source minus the Wilson stencil and then taking an upward square root encloses the exact Euclidean residual of each supplied column. All partial and global reductions are outward. Hexadecimal output represents each finite dyadic endpoint exactly.

## Inverse and trace

For an exact column error $e$, set $r=D_W(m)e$. With the unitary covariant shifts $T_\mu$ of the normalized field, the anti-Hermitian part of the hopping action drops out of the real scalar product, and the Wilson term gives

$$
m\|e\|_2^2+\frac12\sum_{\mu=0}^3\|(1-T_\mu)e\|_2^2
=\operatorname{Re}\langle e,r\rangle
\leq\|e\|_2\|r\|_2.
$$

At the stated mass this proves invertibility and $\|e\|_2\le2592\|r\|_2$. For each of the four spinor columns and each sink, the postpass evaluates the negative real contraction of the supplied column with the corresponding sink row and encloses it by interval arithmetic. It enlarges that interval on each end by the upward product of 2592, the residual norm bound, and the weighted sink row norm bound. Cauchy–Schwarz bounds the difference from the exact contraction by this product, including for the unconjugated sink contraction. The current difference uses row weights $-1/2$ at $t-1$ and $+1/2$ at $t+1$, where $t=\lfloor N/3\rfloor$. The two supports are disjoint for every admitted period. The four resulting intervals add directly for the ordinary trace. For the $\gamma_0$ trace the last two enter with reversed sign. This proves the claim independently of the convergence, rounding history and stopping test of the iterative solver.

## Rational test and physical-size memory

[The fixture](certify_check.py) assigns four noncommuting spatially homogeneous Hurwitz unit links to the directions. The time-circle Wilson matrix and both the clover and traces are formed over the Gaussian rationals. The exact solution is obtained by a fraction-free linear solve and checked by multiplication. A local Hurwitz gauge transformation produces spatially varying links and spinors. A varying positive dyadic scale is then applied to the stored link representatives. The test rounds a supplied iterate to dyadics, introduces a prescribed error, computes the four exact squared residuals and compares them and all six exact trace values to the printed bounds. Each implemented source, seam, normalization and sink enters the test.

```sh
python3 -IB certify_check.py
python3 -IB certify_check.py --side 3
python3 -IB certify_check.py --side 5 --openmp --cxx g++
```

The fixture requires SymPy and a C++17 compiler. Independent serial Clang and two-thread GNU C++ runs passed. The postpass retains $4\cdot9\cdot16N^4$ bytes of rotation intervals and $4\cdot6\cdot3\cdot16N^3$ bytes of clover intervals. At period 36 these are 967,458,816 and 53,747,712 bytes, respectively, plus 1,049,760 bytes of partial reductions with the tested layout. A run certifies a fixed-field contraction. The signed gauge integration at the endpoint remains open.
