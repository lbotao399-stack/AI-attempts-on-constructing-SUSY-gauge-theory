# A summed Wilson current between two empty cuts of the cylinder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. Single-bond electric cost with the thermal divisor

Use the signed law, $Z_1,Z_2$, periods $N,L_1,N,N$ and threshold
$L_1\ge L_*(N)$ of [cylinder (1)–(3)](wilson_cylinder_transport_dec22.md),
**3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**.
Here $N$ is the time period, $\beta=4/g^2$ with $\beta/\log N$ in
a compact positive interval, $m\in J\Subset(-1,\infty)$. Use time
transfer with the original periodic spatial spin, antiperiodic time
and all temporal integrations. Put $\tau=Z_1^{1/N}$.
Use $K$ for the temporal convolution, $B=vF$ for the magnetic
multiplication times the full canonical density and $P_{\rm G}$
for the Gauss projector. On the neutral space use
$G=B^{1/2}K^{1/2}P_{\rm G}$, so $\|G\|_{2N}^2=\tau$ in Schatten
norm. Write $j_e$ for the doubled electric spin on one spatial
bond $e$.

For some fixed $c>0$, uniformly over that bond and the long period,
$$
 \boxed{\displaystyle
  \|G\exp(c\,d(j_e))\|_{2N}^2\le C\tau,\qquad
  \|G(j_e+1)/\sqrt\beta\|_{2N}^2\le C\tau,\qquad
      d(j)=j\log(1+j/\beta).}                                      \tag{1}
$$

Use [one-bond compression (2)–(3)](wilson_static_electric_dec20.md),
**e080d072a2c3aa079791cfacca64f0b786e923e4**.
For $r=\lceil\sqrt\beta\rceil$ and $s$ a nonnegative multiple of $r$,
multiplication by the spin-$s/2$ matrix on $e$ divided by $\sqrt{s+1}$
is an isometry into the static sector with that spin at both ends.
Its compression of the spatial transfer there is $G M_{e,s}(j_e)G^\dagger$
where $M_{e,s}$ is the positive one-link multiplier there. The calculation
uses one relative character and unchanged convolutions off $e$.
By cylinder (1)–(2) its $N$-norm is at most $2^{1/N}\tau$. In particular
there is no sum over the positions of either end. Apply the positive
majorant (3) there at $c=1/32$ and use
$$
     d(nr)\ge n d(r),\qquad d(r)\ge\frac{r^2}{\beta+r}\ge\frac12
                         \quad(\beta\ge4).
$$
After sandwiching by $G,G^\dagger$ the scalar series costs at most
$C\sum_{n\ge0\ {\rm multiples}}(1+n)^2 e^{-n/16}$ in units of $\tau$.
Use finite electric cutoffs then monotone convergence of positive
forms and lower semicontinuity of Schatten norm. This proves the
first bound. For $j\le\beta$, $d(j)\ge j^2/(2\beta)$, and above
$\beta$ it is at least $j\log2$. Thus $(j+1)e^{-c d(j)}/\sqrt\beta$
is uniformly bounded, proving (1).

## 2. Angular derivatives at the two ends of a bond

For one spatial counting profile $f$ let $X(f)$ be the sum of
the canonical annihilators or creators times the corresponding
invariant derivatives $D^i/\sqrt\beta$ of one incident bond in the
endpoint frame, with the adjoint metric contraction of
[angular rows §2](wilson_spread_rows_dec19.md),
**bb7eb2ec7c4a600778b28f5df782417705d75361**.
Here $D^i$ differentiates the link in generator $-\mathrm i\sigma_i/2$
with $\sigma_i$ the Pauli matrices. Allow bounded spin coefficients.
The contraction is invariant, and $X(f)$ preserves the joint bond
spin blocks. On each of them both squares $X^\dagger X,XX^\dagger$
are bounded by
$$
           C\sum_{u\ {\rm spatial\ sites}}|f(u)|^2
              \sum_{e\ni u\ {\rm bonds}}\frac{(j_e+1)^2}{\beta}.
$$
Indeed terms at different sites cancel in the anticommutator with
the adjoint. Even on a shared bond the two endpoint derivatives commute.
At one site use the bounded number of terms and the angular norm
$j_e/2$ for a single generator. Positivity of the two squares gives
the bound separately. Sandwich by $G,G^\dagger$, take the $N$-norm
and use (1) and the triangle inequality **after** this square:
$$
       \|G X(f)\|_{2N}+\|G X(f)^\dagger\|_{2N}
                      \le C \|f\|_2\sqrt\tau .                       \tag{2}
$$
Spectral truncation suffices here too. No electric maximum over the
spatial lattice is used.

## 3. The actual clover–gluino

Insert one full $S_\mu/g$ of [the original current (4)–(5)](../stage30_20261124/wilson/ward/current_and_ward.md),
**05529a8a27a14f7d99d927dc5f1daac5a51e85f5**,
with any one spin readout and the spatial sum with weights $f$ at a
single time. Suppose no other insertions meet its slice or adjoining
transitions. In particular there are no other static legs at these
cuts. In a product with all $2N$ half steps in Schatten exponent
$2N$, this central slice, including its two incident halves, costs at most
$$
                  C\sqrt\beta\,\|f\|_2\,\tau                         \tag{3}
$$
in $N$-norm. The same holds with an individual clover plane or leaf
and fixed spin matrices. Outside this slice keep the remaining
halves and their actual contractions.

For a magnetic leaf this follows by the counting norm of its row
and [joint compression (1),(3)–(5)](wilson_joint_odd_blocks_dec14.md),
**cc6dac600abbedcea6c5fbd9a239033720b0cbf2**. The spatial inverse
used there has the same norm and exponential row sum on the rectangle.
Indeed $B_m\ge(1+m)1$ and the Neumann series has row bounds from
$3/(4+m)<1$ using unitary signed hops. Thus an odd product of at
most three local rows summed with coefficients $f(u)$ costs at
most $C\|f\|_2$ in the relative multiplication. In the latter claim
use the full substitution before compression. Moving one odd word
through the adjoint of another gives only cross anticommutators,
bounded by the exponential row kernel between their bounded supports.
Its row and column sums are bounded, by the same geometric series.

For a temporal leaf use the one-derivative identity in
[ordered contacts §§1–2](wilson_spread_contacts_dec19.md),
**c9731e6b114babd0a7968b0387d9e152d688444f**.
The leaf on its kernel gives one signed endpoint derivative
$D^i/(2\sqrt\beta)$, including the clover coefficient and $1/g$.
The opposite endpoint uses skew adjunction. The derivative commutes
with the convolution half on that side before projection. In the
central coherent integral a lower row gives $c_i B$ and an upper
row gives $B c_i^\dagger$ with its spin matrix. Here $c_i$ is a
canonical annihilator with the indicated site, spin and color.
Move the derivative to its matching outside row, using the full
commutator with $B$ when it changes sides. The undecorated terms
are $G^\dagger G$ with the contracted $X(f)$ on the corresponding
outside, up to the fixed spin factors. They obey (3) by (2).
The commutator differentiates the scalar magnetic exponential or
the spatial hopping exponent. The former gives one row with a
coefficient at most $C\sqrt\beta$ per center. The latter gives
one ordered three-row word on that bond with coefficient at most
$C/\sqrt\beta$. The inverse spatial link is differentiated as
well. Both bounds follow by the preceding joint compression. This
proves (3) including both placements of the temporal leaf.

For later use, at a time with other insertions one can instead
expand the current at a **fixed** site as the four leaves of each
plane with one original gluino. Its coefficient sum costs
$C\sqrt\beta$. This version leaves the two fundamental temporal
entries of a temporal leaf in the product before integration.
It will be used only on a small set of occupied times.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
