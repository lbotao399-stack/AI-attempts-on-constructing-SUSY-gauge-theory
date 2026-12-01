# Volume-uniform errors from finite-range quartic truncation

This note applies to the fixed quadratic and cubic data and the **corrected**
quartic action in [quartic_completion.md](quartic_completion.md). For this
note only, `S_4` means that theorem's `S_4+Delta S_4`. The fields, their
normalizations, and all Majorana and color pairings are unchanged. Kernel
norms below are estimates on the existing coefficients; they do not
renormalize an action or a field.

The exact input is

$$
\delta_0S_2=0,\qquad
\delta_0S_3+\delta_1S_2=0,\qquad
\delta_0S_4+\delta_1S_3+\delta_2S_2=0.
$$

All kernels are those of one infinite-lattice, translation-invariant
construction, subsequently periodized. The conclusions are uniform in
the integer periods of the finite torus. They are classical coefficient
estimates, not normalized quantum expectation estimates.

## 1. What is being bounded

Use a fixed finite Grassmann algebra with ordered generators. For an
element expanded in its ordered exterior monomials, define its coefficient
norm to be the sum of the absolute values of its complex coefficients.
The product satisfies

$$
\|uv\|_{\rm coeff}\le\|u\|_{\rm coeff}\|v\|_{\rm coeff}.
$$

This follows by multiplying the ordered monomials, discarding repeated
generators, and taking the triangle inequality for their signs. Its
constant is one, independent of the number of generators. No absolute
value is assigned to a Grassmann variable. Gauge fields are even and
gluinos are odd elements of this algebra. The constant supersymmetry
parameter is odd. It can be adjoined using additional generators.

Let `F` be the maximum coefficient norm of any field component at any
site, and let `P` be the maximum coefficient norm of the four parameter
components. The ordinary complex gauge-field case is included. The
variation including its parameter is even, so it differentiates a product
by replacing each slot once, with no extra Leibniz sign. All signs already
present in the coefficient tensors and in their Grassmann products remain.

Write an existing degree-`n` action coefficient with one site anchored:

$$
S_n=\sum_{x\in\Lambda}\sum_{r_1,\ldots,r_{n-1}\in\mathbb Z^4}
 \sum_{a_0,\ldots,a_{n-1}}
 K_n^{a_0\ldots a_{n-1}}(r_1,\ldots,r_{n-1})
 \Phi_{a_0}(x)\Phi_{a_1}(x+r_1)\cdots
 \Phi_{a_{n-1}}(x+r_{n-1}).
$$

Here `Phi` denotes the original gauge and gluino components together; `a`
is their finite component label. Periodic fields are used on the right.
Every original factorial, pairing coefficient and sign is included in
`K_n`. Thus this is a representation of the original functional, not a
new normalization. Sums over covering-space displacements implement
periodization, including windings.

The degree-`m` field map in `delta_(m-1)` has kernel

$$
(\delta_{m-1}\Phi)_b(x)
=\sum_{r_1,\ldots,r_m}\sum_{a_1,\ldots,a_m,\sigma}
 L_m^{b;a_1\ldots a_m;\sigma}(r_1,\ldots,r_m)
 \Phi_{a_1}(x+r_1)\cdots\Phi_{a_m}(x+r_m)\xi_\sigma.
$$

Choose this fixed parameter order once. Moving a parameter through a
fermion changes a sign, which is retained in `L_m`.

## 2. A range and norm that survive changes of anchor

For a finite set of site or link-base coordinates define its diameter

$$
\operatorname{diam}(x_0,\ldots,x_s)
=\max_{i,j}|x_i-x_j|_1.
$$

For an action kernel the set includes its anchor and every input. For a
transformation it includes the output site and every input. An action
kernel has `4(n-1)` displacement coordinates and a transformation kernel
has `4m`. In the present construction these dimensions are `4,8,12`.
If link endpoints are included as geometric points, diameter in these
base coordinates increases by at most two.

For `a>=0`, define the following nonnegative kernel bounds:

$$
\begin{aligned}
A_n(a)&=\sum_r e^{a\operatorname{diam}(0,r_1,\ldots,r_{n-1})}
             \sum_{a_0,\ldots,a_{n-1}}|K_n^{a_0\ldots a_{n-1}}(r)|,\\
B_m(a)&=\max_b\sum_r e^{a\operatorname{diam}(0,r_1,\ldots,r_m)}
             \sum_{a_1,\ldots,a_m,\sigma}
                  |L_m^{b;a_1\ldots a_m;\sigma}(r)|.
\end{aligned}
$$

The sum in `A_n` and the maximum output row in `B_m` are intentional.
They give, without a hidden component-count factor,

$$
\frac{\|S_n\|_{\rm coeff}}{|\Lambda|}\le A_n(0)F^n,
\qquad
\max_{x,b}\|\delta_{m-1}\Phi_b(x)\|_{\rm coeff}
\le P B_m(0)F^m.
$$

When a transformation is inserted in an action slot, the two vertices
share the site of that slot. Their union, and hence its external subset,
satisfies

$$
\operatorname{diam}(\text{new external sites})
\le\operatorname{diam}(\text{action vertex})
  +\operatorname{diam}(\text{variation vertex}).
$$

This also holds when the replaced slot was the action anchor. In that
case choose one of the inserted fields as the new anchor. Shifting all
coordinates is a bijective reindexing, while the old shared site becomes
one internal summation variable. The triangle inequality and absolute
summation give the coefficient insertion estimate

$$
\|\delta_{m-1}S_n\|_{a,\,\mathrm{kernel}}
\le n A_n(a)B_m(a).
$$

The factor `n` is exactly the number of differentiated action slots.
Graded permutation averaging cannot increase this norm: diameter is
invariant under permutations and reanchoring. The same is true of
translation of a density before summing it over the lattice.

Using the sum of distances from a distinguished anchor as the
**composition weight** would not justify this estimate. For example,
replace a field at displacement `r` by three fields at that same site.
Its anchored distance sum changes from `|r|_1` to `3|r|_1`. Diameter does
not change. The anchored distance sum is used only to bound Fourier
tails below, where it is valid.

## 3. Finite-range kernels and exact Ward-defect bounds

Take an integer `R>=0`. Delete every action or transformation coefficient
whose vertex diameter exceeds `R`; use a superscript `(R)` for the result.
This cutoff commutes with identical-slot permutations and reality. It
also preserves constant color covariance. Local gauge invariance is not
inferred from these facts.

Define the actual unweighted deleted norms

$$
\epsilon_n^S(R)=\|K_n-K_n^{(R)}\|_0,
\qquad
\epsilon_m^\delta(R)=\|L_m-L_m^{(R)}\|_0,
$$

using the action sum and transformation maximum-row norms of Section 2.
They obey

$$
\epsilon_n^S(R)\le e^{-a(R+1)}A_n(a),\qquad
\epsilon_m^\delta(R)\le e^{-a(R+1)}B_m(a)
$$

for every positive `a` with finite displayed weighted norms. The `R+1`
uses integer lattice distances.

For each pair of orders there is the exact difference decomposition

$$
\delta_{m-1}^{(R)}S_n^{(R)}-\delta_{m-1}S_n
=\delta_{m-1}(S_n^{(R)}-S_n)
 +(\delta_{m-1}^{(R)}-\delta_{m-1})S_n^{(R)}.
$$

It bounds the corresponding coefficient norm by

$$
n\{B_m(0)\epsilon_n^S(R)
       +A_n^{(R)}(0)\epsilon_m^\delta(R)\}
\le n\{B_m(0)\epsilon_n^S(R)+A_n(0)\epsilon_m^\delta(R)\}.
$$

Let `E_k(R)` denote a bound for the degree-`k` Ward tensor. The exact
untruncated identities imply the following explicit bounds:

$$
\begin{aligned}
E_2(R)&\le2\{B_1(0)\epsilon_2^S+A_2(0)\epsilon_1^\delta\},\\
E_3(R)&\le3\{B_1(0)\epsilon_3^S+A_3(0)\epsilon_1^\delta\}
          +2\{B_2(0)\epsilon_2^S+A_2(0)\epsilon_2^\delta\},\\
E_4(R)&\le4\{B_1(0)\epsilon_4^S+A_4(0)\epsilon_1^\delta\}
          +3\{B_2(0)\epsilon_3^S+A_3(0)\epsilon_2^\delta\}
          +2\{B_3(0)\epsilon_2^S+A_2(0)\epsilon_3^\delta\}.
\end{aligned}
$$

Each epsilon is evaluated at `R`. Consequently the variation restricted
to field degrees at most four has coefficient norm per volume bounded by

$$
P\{E_2(R)F^2+E_3(R)F^3+E_4(R)F^4\}.
$$

In terms of the common weighted norms, this is at most

$$
\begin{aligned}
Pe^{-a(R+1)}\bigl[&4A_2(a)B_1(a)F^2\\
 &+\{6A_3(a)B_1(a)+4A_2(a)B_2(a)\}F^3\\
 &+\{8A_4(a)B_1(a)+6A_3(a)B_2(a)
                    +4A_2(a)B_3(a)\}F^4\bigr].
\end{aligned}
$$

This is a controlled failure of the SUSY Ward identity for a finite-range
action and finite-range transformations. It does not rely on exact
cancellation after truncation.

## 4. The field-order error must also be retained

The full variation of the polynomial action `S_2+S_3+S_4` by
`delta_0+delta_1+delta_2` also contains degrees five and six. The quartic
construction did not cancel them. For the finite-range polynomials the
full coefficient norm per volume is bounded by

$$
\begin{aligned}
P\bigl[&E_2(R)F^2+E_3(R)F^3+E_4(R)F^4\\
 &+\{4A_4(0)B_2(0)+3A_3(0)B_3(0)\}F^5
   +4A_4(0)B_3(0)F^6\bigr].
\end{aligned}
$$

The last two terms are respectively bounds for
`delta_1 S_4+delta_2 S_3` and `delta_2 S_4`. Truncated norms can replace
the untruncated ones to improve them. Increasing `R` controls the first
three terms; it does not remove the last two. Reducing the field bound
or constructing the next orders is a separate operation.

Once the weighted constants and `F,P` are certified, denote the square
bracket multiplying `P exp[-a(R+1)]` in Section 3 by its actual numerical
value. If that value times `P` is positive, choosing

$$
R\ge\max\left\{0,
 \left\lceil\frac1a\log\frac{
 P[\text{displayed degree-two through degree-four bracket}]}{\varepsilon}
 \right\rceil-1\right\}
$$

guarantees a Ward defect through quartic degree at most `epsilon` per
volume. For a bound on the **full polynomial variation**, first subtract
the explicit degree-five and degree-six bound from the desired tolerance;
the remainder must be positive before applying this radius criterion.

## 5. A positive finite formula for tails in up to twelve dimensions

Suppose a chosen Fourier kernel is holomorphic on a neighborhood of the
closed momentum strip of width `rho>0`. Let `C` bound the component sum
of its Fourier symbol there, using the maximum output row for a
transformation. Cauchy contour shifts give

$$
\sum_{\text{components}}|K(r)|
\le C\exp\{-\rho\sum_i|r_i|_1\}.
$$

The sum on the left has the corresponding row interpretation. If the
number of scalar displacement coordinates is `d`, it is `4(n-1)` or
`4m` above. Put `t=exp(-rho)`. Since

$$
\operatorname{diam}(0,r_1,\ldots,r_s)
\le\sum_i|r_i|_1,
$$

the deleted diameter tail is at most `C` times the following **exact**
positive lattice tail:

$$
\begin{aligned}
\sum_{\substack{v\in\mathbb Z^d\\ |v|_1>R}}t^{|v|_1}
=t^{R+1}\sum_{j=1}^d2^j\binom dj
 \sum_{k=0}^{j-1}\binom R{j-1-k}
           \frac{t^k}{(1-t)^{k+1}}.                 \tag{5.1}
\end{aligned}
$$

The convention is that a binomial coefficient vanishes when its lower
index exceeds the nonnegative upper index. All summands in (5.1) are
nonnegative. There is no cancellation of a large total against a large
partial sum.

To derive it, a vector of norm `s>=1` with exactly `j` nonzero coordinates
has `2^j binom(d,j) binom(s-1,j-1)` choices. Write `s=R+1+n` and use

$$
\binom{R+n}{j-1}
=\sum_{k=0}^{j-1}\binom R{j-1-k}\binom nk,
\qquad
\sum_{n\ge0}\binom nk t^n=\frac{t^k}{(1-t)^{k+1}}.
$$

For comparison, the full lattice sum and a weighted-norm bound are

$$
\sum_{v\in\mathbb Z^d}t^{|v|_1}
=\left(\frac{1+t}{1-t}\right)^d,
\qquad
\|K\|_a\le C
 \left(\frac{1+e^{-(\rho-a)}}{1-e^{-(\rho-a)}}\right)^d
\quad(0<a<\rho).
$$

Thus (5.1), applied in dimensions `4,8,12`, supplies explicit epsilons
for all six kernel families. Its equality concerns the anchored
`l1`-ball tail; it is an upper bound, not an asserted equality, for the
diameter cutoff.

## 6. Periodization and computable certification

Periodize **after** truncating the covering-space kernels. The sum of
absolute values of the periodized coefficients is bounded by the sum
before periodization. The same holds for deleted tails. There is no
requirement that a period exceed `2R`; windings and coincidences on a
small torus can only reduce these upper bounds. The sum over the action
anchor contributes exactly `|Lambda|`, which has already been divided
out. This proves volume uniformity.

The current global construction uses Cartan's theorem B. It proves that
some strip width and finite kernel bounds exist; it does not supply a
selected global kernel evaluator or certified numerical values of those
constants. Therefore this note does **not** assert a numerical radius for
the actual regulator from that existence theorem alone. A radius
certificate requires a concrete representative with rigorous bounds on
its complex strip, or direct certified bounds on its coefficient tails.

There is also an a posteriori route that needs no unknown Cartan
constants. Given explicit finite-range action and transformation kernels,
form every insertion in the three Ward tensors, retaining all graded
signs and reanchoring each resulting action density. Their support has
diameter at most `2R`. Sum the absolute values of the resulting ordered
coefficients. The resulting three finite sums are certified `E_2,E_3,E_4`
for that candidate on **every** periodic volume. Rational coefficients
can be computed exactly; interval enclosures for coefficients also give
rigorous upper bounds. This certifies the candidate's actual defect
without assuming that it approximates a particular exact solution.

## 7. Classical and quantum claims are different

The bounds control action coefficients and classical variations on
fields with the stated coefficient norm bound. They do not establish a
small normalized quantum Ward expectation. Such a conclusion additionally
requires control of the integration functional, its normalization, and
the measure/Jacobian contribution to the Ward identity. A new
four-gluino interaction also prevents importing the original bilinear
Pfaffian statement without a separate argument.

Even a bosonic action perturbation bounded by `|Lambda| epsilon` produces
the elementary weight-ratio bound `exp(|Lambda| epsilon)`, which is not
volume uniform. For complex or signed weights, a small denominator can
further amplify normalized errors. Uniform quantum conclusions need
additional positivity or cancellation estimates and appropriate
correlation control. None is inferred here from exponential classical
locality.

[finite_range_error_bounds.py](finite_range_error_bounds.py) checks the
positive tail identity in dimensions through twelve, the anchor-change
and composition bounds, and an exactly exponentially decaying convolution
Ward identity whose independent finite-range truncations have a nonzero
defect. That last model tests the error mechanism; it is not substituted
for the actual fixed SUSY kernels.
