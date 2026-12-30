# Two sector nodes: proofs on paper

`SectorExpansion` and `SectorContinuation` of `LatticeGap/Nodes.lean` follow from their written hypotheses. This note has the proofs. They are
**not formalized**, apart from the bookkeeping in §6, and the nodes stay open in Lean. Author: a Claude agent, not the one that stated the nodes.

Averages over the vacua and countable dense sets of test functions alone do not give a bound in almost every vacuum (§5, sliding bump).
The missing input is `Decomposes.operators`: almost every vacuum satisfies locality and the spectrum condition, so products
converge along every shrinking sequence (Lemma 4).

## 1. Notation and what is used

`C` = `forwardCone`. `<p,x> = p0 x0 - p1 x1 - p2 x2 - p3 x3`. `f~(p) = int f(x) e^{i<p,x>} dx`; this is `symbol f p`.
`h_y(x) = h(x-y)`. "Good" sector: `Operators` holds there. By `Decomposes.operators` almost every sector is good.
`|v|_k = ||(1+H)^k v||` for smooth `v`; `(1+H)^k` is `U.energy k`.

By `Relativity.spectrum` and the spectral theorem for the translations, the joint spectral measure of `(H,P)` lives on `C`. So:

* `H >= 0`, `|v|_k` increases with `k`, and `|P| <= H`.
* `U.smooth` is the intersection of all `D(H^k)`. With the norms `|.|_k` it is complete, so it is a Frechet space.
* `U.smooth` is dense in the Hilbert space (vectors `int g(y)U(y)v dy`).

**Words.** `A` is the space of finite complex combinations of words `(V1,h1)...(Vn,hn)`, with labels `Vi : T.L` and compactly supported
`hi : Test`. For `X` in `A` let `X_T` be the vector `sum c * phi_V1(h1)...phi_Vn(hn) Omega` of `T`, and `X_a` the vector of the
sector `a`. The labels are the same, so both make sense. The vectors `X_T` form `T.localVectors`. The same holds for `X_a`.

**Adjoint.** Taking the conjugate of `field_star` gives `<phi_V(h)v, w> = <v, phi_{star V}(conj h) w>` (Lean: `adjoint_left`). It is not
needed that `star` is an involution. So there is a formal word combination `Y* X` in `A`, given by labels and test functions only, with

    <Y_T, X_T> = vev T (Y*X),     <Y_a, X_a> = vev_a (Y*X)  in each good sector.                         (1)

By `average`, `a -> <Y_a,X_a>` is a.e. measurable and integrable, and `int <Y_a,X_a> dmu = <Y_T,X_T>`. In particular

    int ||X_a||^2 dmu = ||X_T||^2 .                                                                        (2)

This is the isometry into the direct integral. It follows from `average`. The decomposition need not come from the central algebra.

## 2. Lemmas for both statements

**Lemma 1 (energy norms average too).** *For each `X` in `A` and `k` there is `X^(k)` in `A` with `(1+H)^k X_T = (X^(k))_T`, and
`(1+H_a)^k X_a = (X^(k))_a` in every good sector. So `a -> |X_a|_k^2` is integrable with integral `|X_T|_k^2`.*

Proof. Only `Fields` is used, so the argument holds in `T` and in good sectors. By `field_trans`,
`U(te0) phi_V(h) v = phi_V(h_{te0}) U(te0) v`. Differentiate at `t = 0`. The quotient `(h_{te0}-h)/t` converges to `-d_0 h` in the
Schwartz topology, and `(U(te0)v - v)/t` converges to `gen e0 v` in each energy norm. With `field_bound` at `k = 0` this gives

    P0 phi_V(h) v = phi_V(i d_0 h) v + phi_V(h) P0 v .

`P0 Omega = 0` by `vacuum_trans`. So `P0` acts on words as a derivation, by a formula in the test functions only. The supports stay
compact. Now use (2). QED

**Lemma 2 (localization in the sectors).** *For measurable `E` in `Lambda` there is a bounded operator `T_E` on the Hilbert space of `T`
with `0 <= T_E <= 1` and `<Y_T, T_E X_T> = int_E <Y_a,X_a> dmu`. Its root `R_E = T_E^{1/2}` maps smooth vectors to smooth vectors, commutes
with `(1+H)^k`, and commutes with each `phi_V(h)`, `h` of compact support, on smooth vectors.*

Proof.

1. The form `int_E <Y_a,X_a> dmu` is positive, and its value at `Y = X` is at most `||X_T||^2` by (2). So it is well defined on the vectors
   `X_T`. These are dense (`cyclic` with `k = 0`, and smooth vectors are dense). This gives `T_E`.
2. *Translations.* By `field_trans` and `vacuum_trans`, `U(y)X_T = (X_y)_T` and `U_a(y)X_a = (X_y)_a`, where `X_y` has the shifted test
   functions. So `T_E` commutes with `U(y)`, by the unitarity of `U_a(y)`. Hence it maps smooth vectors to smooth vectors and
   commutes with `(1+H)^k`.
3. *Fields.* By (1) and the adjoint formula in the sectors and in `T`

       <Y_T, T_E phi_V(h) X_T> = int_E <Y_a, phi_V(h) X_a> = int_E <phi_{V*}(h-) Y_a, X_a>
                               = <phi_{V*}(h-) Y_T, T_E X_T> = <Y_T, phi_V(h) T_E X_T> .

   So `T_E phi_V(h) = phi_V(h) T_E` on local vectors. By `cyclic` they are dense in the smooth vectors in each energy norm. By `field_bound`
   and step 2 the identity holds on all smooth vectors.
4. `R_E` is a norm limit of polynomials in `T_E`. So steps 2 and 3 hold for `R_E`, again by `field_bound`. QED

With Lemma 1: `|R_E X_T|_k^2 = <(X^(k))_T, T_E (X^(k))_T> = int_E |X_a|_k^2 dmu`.                             (3)

**Lemma 3 (countably many words).** *There is a countable subset `A0` of `A` such that in every good sector `{X_a : X in A0}` is dense in the
smooth vectors in each energy norm.*

Proof. By `LabelSpaces.dim_finite, dim_top` the space `T.L` has a countable spanning set. The Schwartz space is separable and metrizable,
so there is a countable set of compactly supported functions that is dense in all compactly supported ones in the Schwartz topology. Take
words with these labels and functions, and coefficients in `Q + iQ`. By `field_bound`, used once for each factor, `X_a` depends
continuously on the functions in each energy norm. Now use `cyclic` in the sector. QED

`A0` does not depend on the sector.

## 3. `SectorExpansion`

## 3.1 Products converge in a good sector

**Lemma 4.** *Let a theory satisfy `Fields`, `Locality` and `spectrum`. Let `V`, `W` be labels, and `v`, `w` smooth vectors.*

* *(a) There is a smooth function `k(xi,eta)` on the open set of pairs with `xi - eta` spacelike, such that near each such pair
  `(x,y)`: `<w, phi_V(f) phi_W(g) v> = int int k f g` for all `f`, `g` with supports close to `x` and `y`.*
* *(b) There is a smooth function `k'(xi)` on `R^4` with `<w, phi_V(f) v> = int k' f`.*

*So for `x0 = y0`, `x != y`, and ALL sequences `ShrinksTo x f`, `ShrinksTo y g`: `<w, phi_V(f_j) phi_W(g_j) v> -> k(x,y)`. The limit does not
depend on the sequences and is continuous in `(x,y)`. Likewise for one field at `0`.*

The last part follows because `f_j`, `g_j` are probability densities with shrinking supports.

Proof of (a). Let `K_{w,v}(f,g) = <w, phi_V(f) phi_W(g) v>`. By `field_bound` twice, `|K_{w,v}(f,g)| <= c p(f) p'(g) ||w|| |v|_N`. The
seminorms `p`, `p'` do not depend on `v`, `w`. By the kernel theorem `K` is a tempered distribution on `R^8`. Since `par^2 = 1` (Lean:
`par_sq`) each label is a sum of an even one and an odd one. So let `V`, `W` have fixed parity.

Take `chi1`, `chi2` in `C_c^inf`, with supports close to `x` and `y`, so that all pairs of points of the supports are spacelike. Let
`e_k(xi) = e^{i<k,xi>}`, `R = |k|+|l|`, and `M(k,l) = K(chi1 e_k, chi2 e_l)`. We show that `M` decays faster than each power of `R`. Then
`(chi1 x chi2) K` has compact support and a rapidly decaying Fourier transform, so it is a smooth function. This is (a).

*(i) Total momentum.* By `field_trans`, `K_{w,v}(f_y,g_y) = K_{U(-y)w,U(-y)v}(f,g)`. Differentiate in `y`:

    K_{w,v}(D_mu F) = K_{gen w, v}(F) + K_{w, gen v}(F),     D_mu = d/dxi_mu + d/deta_mu .

`D_mu(chi1 e_k x chi2 e_l)` is `+- i (k+l)_mu` times the same function, plus a term with a derivative of `chi1 x chi2`. By induction
`|(k+l)^alpha M(k,l)| <= c_alpha (1+R)^m` for all `alpha`, and `m` does not depend on `alpha`. So `M` decays rapidly where
`|k+l| >= 0.4 R`.

*(ii) One field, one direction.* Let `d = 0.05` and `Gamma = {p : dist(p,C) <= d|p|}`. **Claim:** `|phi_W(chi2 e_l) v|_N` decays rapidly in
`|l|` for `-l` not in `Gamma`, for each `N` and each smooth `v`. Let `s = |l| >= 1`, so `dist(-l,C) > d s`.

* Let `theta` be a smooth cutoff, `1` on the ball of radius 2, `0` outside radius 4. Put `d' = d/16`. Let `g` be the Schwartz function with
  `g~(p) = theta(p/(d's))`, and `G = int g(y)U(y)dy = g~(H,P)`. On `C` the function `1-g~` is nonzero only where `|p| > 2d's`, so
  `p0 > d's`. So `|(1-G)v|_n <= c_j s^{-j} |v|_{n+j}` for all `j`.
* `(chi2 e_l)~(p) = chi2~(p+l)`. Split `chi2 e_l = h1 + h2` with a smooth cutoff in `p`, such that `h1~` lives in `|p+l| <= ds/2` and `h2~` in
  `|p+l| >= ds/4`. All Schwartz seminorms of `h2` decay rapidly in `s`, since `chi2~` is a Schwartz function.
* *`phi_W(h1) G v = 0`.* For Schwartz `g'` with `G' = int g'(y)U(y)dy`, `field_trans` gives

      G' phi_W(h1) G v = int du phi_W(H_u) U(u) v,   H_u(x) = int g'(y) g(u-y) h1(x-y) dy .

  `H_u~` is the product of `h1~` with a function that lives in `supp g'~ - supp g~`. So the vector is zero if `supp g'~` does not meet
  `Z = supp h1~ + supp g~`. `Z` is in the ball of radius `ds/2 + ds/4` about `-l`, so it does not meet `C`. By `SpectrumIn` the vector is
  also zero if `supp g'~` does not meet `C`. By a partition of unity it is zero for each `g'~` in `C_c^inf`. Let `G' -> 1` strongly.
* `phi_W(chi2 e_l)v = phi_W(h2)Gv + phi_W(chi2 e_l)(1-G)v`. The first term decays rapidly by the bound on `h2`. In the second one a power of
  `s` from `chi2 e_l` stands against `|(1-G)v|_n`. Both use `field_bound`. This is the claim.

So `|M(k,l)| <= ||w|| c (1+|k|)^m |phi_W(chi2 e_l)v|_N` is, for `-l` not in `Gamma`, rapidly decaying in `|l|`, up to a power of `|k|`.

*(iii) The other order.* The supports are spacelike. By `Locality`, `M(k,l) = +- <w, phi_W(chi2 e_l) phi_V(chi1 e_k) v>`. (Even and any label:
`local_even`, in one of its two orders. Two odd labels: `local_odd`.) So (ii) with the roles exchanged gives rapid decay in `|k|`, up to a
power of `|l|`, if `-k` is not in `Gamma`.

*(iv) These cover everything.* For `p` in `Gamma` one has `p0 >= 0.6|p|`: the nearest point `c` of `C` has `|c| >= 0.95|p|` and
`c0 >= |c|/sqrt 2`, so `p0 >= 0.67|p| - 0.05|p|`. If `-k` and `-l` are both in `Gamma`, then `|k+l| >= 0.6 R`, and (i) applies. If
`|k+l| < 0.4R`, then `|k| <= 3|l|` and `|l| <= 3|k|`, and one of `-k`, `-l` is not in `Gamma`. So (ii) or (iii) gives rapid decay in `R`. QED (a)

Proof of (b). Step (i) alone: `k^alpha <w,phi_V(chi e_k)v>` is bounded by `c_alpha (1+|k|)^m` for all `alpha`. QED

The Lorentz group, the charges and uniqueness of the vacuum are not used.

## 3.2 The bound in almost every sector, for countably many data

Fix `T`, `D`, `S` as in the statement. Let `N = S.weight`, `delta = S.delta`. Fix an integer `q >= 0`, a pair `(x,y)` in
`Z_q = Shape q (r0 q)` with `x0 = y0 = 0`, labels `V` in `dim n` and `W` in `dim m`, and words `X`, `Y` in `A`. Let `B >= 0` be the constant
(or `max(C,0)`) from `S.remainder` for `q, V, W`. Choose **one** triple of sequences `f, g, e` that shrink to `x, y, 0`. Let

    A_j v = phi_V(f_j) phi_W(g_j) v - c(x,y)VW v - phi_{D(x,y)VW}(e_j) v,     r_j(a) = <Y_a, A_j X_a> .

`f_j, g_j, e_j` have compact supports (`ShrinksTo`), so `r_j` is a finite sum of functions in `average`: measurable and integrable.
Here `r_j` stands for this sum of `vev_a` of words, which is defined for every `a`. It is `<Y_a, A_j X_a>` in every good sector.

1. *Averaged bound on each set.* For measurable `E` by Lemma 2

       int_E r_j dmu = <Y_T, T_E A_j X_T> = <R_E Y_T, A_j R_E X_T> .

   `R_E Y_T` and `R_E X_T` are fixed smooth vectors of `T`. `S.remainder` for them, for every `s > 0`, and (3) give

       limsup_j |int_E r_j dmu| <= B |x-y|^delta (int_E |Y_a|_N^2 dmu)^{1/2} (int_E |X_a|_N^2 dmu)^{1/2} .          (4)

2. *Pointwise limit.* By Lemma 4, in each good sector `r_j(a)` converges to a number `r(a)`.
3. *No domination is needed.* By Egorov, for each `i` there is a set `L_i` with `mu(L_i) > 1 - 1/(i+1)` on which the convergence is uniform. So on `L_i`
   `|r| <= |r_J| + 1` for some `J`, and `r` is integrable there. For `E` in `L_i` the integrals in (4) converge to `int_E r dmu`.
4. *From sets to points.* So for `E` in `L_i`, real `t` and rational `z > 0`

       int_E Re(e^{it} r) dmu <= (1/2) B |x-y|^delta int_E ( z |Y_a|_N^2 + z^{-1} |X_a|_N^2 ) dmu .

   So the integrands obey this inequality almost everywhere on `L_i`, for all rational `t` and `z` at once (Lean: `pointwise_of_sets`). Take the
   infimum over `z` and the supremum over `t`. The union of the `L_i` has full measure. So for almost every `a`

       |r(a)| <= B |x-y|^delta |Y_a|_N |X_a|_N .                                                                    (5)

The null set in (5) depends on `(q, x, y, V, W, X, Y)`. Use countably many of these: all `q`; `(x,y)` in a countable dense subset of `Z_q`; `V`,
`W` in finite bases of `dim n`, `dim m`; `X`, `Y` in `A0`. So there is **one** null set. Outside it the sector is good and (5) holds for all these
data. No test function or sequence is in this list: by Lemma 4 the number `r(a)` is the same for all shrinking sequences.

## 3.3 All vectors, all points, all labels, all sequences

Fix a sector `a` outside the null set. For smooth `v`, `w` of the sector let `r[x,y](w,v)` be the limit of `<w, A_j v>`. By Lemma 4 it
exists and does not depend on the sequences.

1. *All vectors.* Fix `(x,y)` in the countable set. The forms `(w,v) -> <w,A_j v>` are continuous in the energy norms by `field_bound`, and they
   converge at each pair. For fixed `w` they are linear in `v`, and by Banach-Steinhaus on the Frechet space of smooth vectors the limit is
   continuous in `v`; the same holds in `w` for fixed `v`. A form on a Frechet space that is continuous in each variable is jointly continuous (Baire).
   So `|r[x,y](w,v)| <= c |w|_M |v|_M` for some `M`, `c`. They may
   depend on everything; only continuity is used. By Lemma 3 approximate `w`, `v` by `Y_a`, `X_a` with `X`, `Y` in `A0`, in the norm of order
   `max(M,N)`. So (5) holds for all smooth `w`, `v`, with `B` and `N` unchanged.
2. *All points.* Fix `w`, `v`. On `Z_q` the function `r[x,y](w,v)` is `k(x,y) - c(x,y)VW <w,v> - F(D(x,y)VW)`, where `F(U) = lim <w,phi_U(e_j)v>`
   is a linear functional on labels. `k` is continuous by Lemma 4. The other two terms are continuous on `Shape q (r0 q)` by `S.continuous`,
   with the functional `F`. So (5) holds on all of `Z_q`.
3. *All labels.* `r` is bilinear in `V, W`. Expand in the bases. The constant for `V = sum v_i V_i`, `W = sum w_j W_j` is
   `sum |v_i||w_j| B_ij`.
4. *All sequences.* For any shrinking `f, g, e` and any `s > 0`, `|<w,A_j v>| <= |r| + s` for large `j`. This is `remainder` in the sector for
   integer shapes.
5. *All `kappa`.* `Shape kappa r` increases with `kappa`. Take `r0'(kappa) = r0(ceil kappa)`. All other clauses of `ShortDistance` speak only
   about `c`, `D` and labels, which are the same in the sector. So `S'` exists with `S'.c = S.c` and `S'.D = S.D`. This step is checked in Lean
   (`expansion_of_integer_shapes`, `sectorExpansion_of_rem`). **QED**

Not used: `LabelRotations`, `VacuumUnique`, the charges, `StressCharge`.

## 4. `SectorContinuation`

## 4.1 The function in the tube, in one theory

Let a theory satisfy `Fields` and `spectrum`. Fix labels `V1..Vk`.

*Distribution.* `(h1..hk) -> phi_V1(h1)...phi_Vk(hk) Omega` is multilinear, with norm at most a constant times a product of Schwartz seminorms
(`field_bound`, `k` times). By the kernel theorem it extends to a continuous linear map `Phi : S(R^{4k}) -> H`. Let `w(Psi) = <Omega, Phi(Psi)>`.
Then `|w(Psi)| <= ||Phi(Psi)||`, since `||Omega|| = 1`.

*`k = 0`:* put `G = 1`. *`k = 1`:* `w(h) = v int h` by translation invariance; put `G = v`. Here the tube is all of `C^4`, and
`Continues` holds. Let now `k >= 2`.

*Support.* `w` is invariant under translations, so `w(Psi) = w'(int Psi dx_1)` with a tempered distribution `w'` in `xi_j = x_{j+1}-x_j`,
`j = 1..k-1`. Let `w^` be its transform: `w'(psi) = w^(psi~)`, `psi~(p) = int psi(xi) e^{i sum <p_j,xi_j>} dxi`. Put `G = int g(y)U(y)dy` between
the fields `j` and `j+1`. By `field_trans` and `vacuum_trans` this multiplies `psi~` by `g~(p_j)`. If `supp g~` does not meet `C`, then `G = 0`
on all vectors (`SpectrumIn`). So `g~(p_j) w^ = 0`, first on products, which are dense, then everywhere. So `w^` is supported in `C^{k-1}`.

*Laplace transform.* Let `beta` be smooth with bounded derivatives, `1` near `C`, and `0` at distance more than 1 from `C`. For `Im zeta_j` in the
open cone let `E_zeta(p) = prod_j beta(p_j) e^{i<p_j,zeta_j>}`. For `eta` in the open cone `<p,eta> >= c|p| - c'` on `supp beta`, with
`c > 0`. So `E_zeta` is a Schwartz function and is holomorphic in `zeta` as such. Put

    G(z) = w^(E_zeta),   zeta_j = z_{j+1} - z_j .

`G` is holomorphic on `tube k`.

*Boundary value.* In `Continues` the shift is `Im zeta_j = eps e0`. For compactly supported `h_j`

    int G(x + i eps (0,e0,2e0,..)) prod h_j(x_j) dx = w^( prod_j beta(p_j) e^{-eps p_j0} * psi_h~ ),   psi_h = int (h1 x .. x hk) dx_1 .

For `eps -> 0` the argument converges to `prod beta(p_j) psi_h~` in the Schwartz topology, because `p_j0 >= -1` on `supp beta`. So the limit is
`w'(psi_h) = <Omega, phi_V1(h1)...phi_Vk(hk) Omega>`. This is `Continues`. It holds for all `k` and all `V`.

**Lemma 5 (Euclidean points).** *Let `f` be `TimeOrdered`. There is a Schwartz function `Psi_f` on `R^{4k}`, which depends on `f` only and not on the
theory, with `int G(euclid x) prod f_j(x_j) dx = w(Psi_f)`.*

Proof. For `k = 0, 1` take `Psi_f = 1` and `Psi_f = f_1`. Let `k >= 2`. The supports are compact and ordered in time. So there is `s0 > 0` with
`s_j := (x_{j+1}-x_j)_0 >= s0` for all points of the supports. So `euclid x` stays in a compact part of the tube. There
`zeta_j = (i s_j, xi_j)` and `i<p_j,zeta_j> = -p_j0 s_j - i p_j.xi_j`. The integral is `w^(Theta_f)` with

    Theta_f(p) = int prod_j beta(p_j) e^{-p_j0 s_j - i p_j.xi_j} prod_i f_i(x_i) dx .

It is a Schwartz function, since `p_j0 s_j >= s0 c|p_j| - c''` on `supp beta`. Let `psi_f` be the function with `psi_f~ = Theta_f`, and
`Psi_f(x) = rho(x_1) psi_f(xi)` with a fixed `rho` in `C_c^inf`, `int rho = 1`. QED

**Lemma 6 (uniqueness).** *In one theory at most one function on `tube k` satisfies `Continues`.* The limit in `Continues` is only for products of
test functions and one direction, so we prove it.

Proof. Let `F` be the difference of two such functions, and `eta = (0,e0,2e0,..)`. For `h = (h_j)` in `C_c^inf` let
`F_h(z) = int F(z-x') prod h_j(x'_j) dx'`. It is holomorphic on the tube. By `Continues` for the reflected and shifted `h_j`,
`F_h(x + i eps eta) -> 0` for **each** real `x`.

* `k >= 2`: fix `x`. `g(z) = F_h(x + z eta)` is holomorphic for `Im z > 0`, and `g(s+i eps) -> 0` for each real `s`. The sets
  `{s : |g(s+i eps)| <= n for 0 < eps <= 1}` are closed and cover the line. By Baire one of them contains an interval `I`. So `g` is bounded on
  `I x (0,1]` with boundary value 0 at each point. Average in `s` with a smooth bump: the averages extend by 0 continuously to the interval, so by Schwarz
  reflection they are holomorphic across it and vanish. So `g = 0`. (Lean: `moll_zero` in `Checks/Radial.lean`, `continues_unique` in `Checks/Tube.lean`.) Hence `F_h = 0` at all points `x + i eps eta`. A holomorphic
  function on a connected tube that vanishes for all real parts at one imaginary part is zero.
* `k = 1`: `eta = 0`, and `F_h = 0` on the real points. The conclusion is the same. `k = 0`: one point.

Let the `h_j` tend to delta functions. So `F = 0`. QED

## 4.2 The average

For good `a` let `G a k V` be the function of 4.1 in the sector, for all `k`, `V`. For the other `a` put `G a = 0`. This gives the first claim, with the
one null set of bad sectors.

Let `W` satisfy `Continues T V W`. By Lemma 6 `W` is the function of 4.1 for `T`. Let `f` be `TimeOrdered`. Write `Phi_a`, `w_a` for the objects of the
sector. By Lemma 5 it remains to show, for `Psi = Psi_f`:

    a -> w_a(Psi) is integrable, with integral w_T(Psi).                                                            (6)

1. Let `P0` be the span of the products `h1 x .. x hk` with `h_j` in `C_c^inf`. For `Psi` in `P0`, (6) is `average`, and by (2) and `||Omega_a|| = 1`

       int |w_a(Psi)| dmu <= ( int ||Phi_a(Psi)||^2 dmu )^{1/2} = ||Phi_T(Psi)|| .                                  (7)

2. `P0` is dense in `S(R^{4k})`. Take `Psi_n -> Psi_f` with `Psi_n` in `P0`. In each good sector `w_a(Psi_n) -> w_a(Psi_f)`, since `w_a` is
   continuous. The constants of this continuity may depend on `a` in any way.
3. By (7) for `Psi_n - Psi_m` and the continuity of `Phi_T`, the functions `a -> w_a(Psi_n)` form a Cauchy sequence in `L^1(mu)`. The limit in `L^1`
   agrees almost everywhere with the pointwise limit `w_a(Psi_f)`. So this function is measurable and integrable, and its integral is
   `lim w_T(Psi_n) = w_T(Psi_f)`. **QED**

So no bound on compact subsets of the tube that is integrable in `a` is assumed. (7) gives what is needed after smearing: the growth is measured in
the mixture. Not used: `LabelSpaces`, `Locality`, the Lorentz group, `VacuumUnique`.

## 5. Attempts to break the statements

* **Sliding bump.** Let `Lambda = [0,1]` and `r_j` the indicator of the `j`-th interval of the typewriter sequence. Then `int_E r_j -> 0` for all `E`, so
  (4) holds with `B = 0`, but `limsup r_j(a) = 1` for all `a`. So (4) alone gives no sector bound, and a subsequence is not enough, since `remainder` asks for all
  sequences. Lemma 4 excludes this: in a good sector the limit exists. This is where `Locality` and `spectrum` of the sector enter. A weaker
  `Decomposes` without `operators` would leave this proof open.
* **Loss of the energy order.** An average bound at order `N` could give another order in a sector if only averages over all of `Lambda` were known. (4) holds for
  every set `E` with the same `N` and `B`, because `S.remainder` holds for all smooth vectors, in particular for `R_E X_T`.
* **Order of quantifiers.** `remainder` fixes `x, y`, the sequences, `v`, `w`, `s` before `j`. So convergence for fixed vectors is enough. No norm convergence in `j` and no
  uniform rate is needed or claimed.
* **An arbitrary `D`.** Only (1) and (2) are used. No measurable structure on the Hilbert spaces of the sectors is needed.
* **Test functions.** `average` is for compact supports only. All functions in `ShrinksTo`, `TimeOrdered` and `Continues` have compact supports. `Psi_f` has
  not; step 2 of 4.2 treats it.
* **`star star`.** Not assumed to be 1 in the package, and not needed (section 1).
* **Constant `C < 0`, `kappa < 0`, `f_j = 0`, `k = 0, 1`.** Covered.

## 6. Lean

`LatticeGap/Checks/Sector.lean` proves these bookkeeping steps:
`adjoint_left`, `par_sq`, `pointwise_of_sets` (3.2 step 4), `expansion_of_integer_shapes` and `sectorExpansion_of_rem` (3.3 step 5).
Lemmas 1-6, steps 1-3 of 3.2 and steps 1-4 of 3.3 are not in Lean.

Tools cited and not proved here: spectral theorem for the translations, nuclear (kernel) theorem for Schwartz spaces, Banach-Steinhaus, Egorov, Baire,
characterization of smooth functions by Fourier decay.

