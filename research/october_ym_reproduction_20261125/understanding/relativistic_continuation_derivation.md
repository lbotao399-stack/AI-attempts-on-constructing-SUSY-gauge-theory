# Strict complex times and the complete joint boundary distribution

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task: #112, `october-pure-reproduction`.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
Original source: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
Mathematical-library revision: `81a5d257c8e410db227a6665ed08f64fea08e997`.

This unit reads the actual positive complex-time semigroup, C01–C04,
`Shift.Ridge/Breath/Osc` and same-hierarchy contour uniqueness. It derives the
complete strict-time multilinear correlation function and its joint tempered
boundary. The later spectrum, Lorentz covariance, locality and field-domain
producers remain separate inputs. Source reading and the accompanying lexical
receipt do not execute Lean or certify the full construction.

## 1. The actual inputs and common labels

In the original `Bid.Pantry`, `S` is the original table, `T` is the table
being continued, `V` is its Osterwalder–Schrader chamber, `P` its derivative
plan on the original labels, and `A` its complete slab operator family.
The contract supplies:

- `S.Hierarchy` and `T.Hierarchy`;
- `T.respects S`;
- `P.Inclusions S` and `P.Inclusions T`;
- `P.Derivatives T` and `A.Laws P`.

Both choices `T = S` and `T = α.ensemble α.atPoint` are used by the actual
construction. Every continued label is in the same original `S.Union`.
The second choice uses its own original chamber and slabs.

The original `S.Union` is the directed union of the all-spectator response
spaces. Its original inclusion is `S.pin`. The `P.covered` and `P.joint`
proofs give, respectively, a finite degree containing one label and a common
finite degree containing every label in a finite word. For `P.joint`, the
native degree is the maximum of the finitely many representing degrees; the
original `P.rise` moves each representative there and `P.stays` preserves
its response.

`P.uniqueLift` checks two representatives at their common maximum degree.
Injectivity of `S.pin` identifies them there. This produces a unique linear
map on the whole directed union from compatible maps at every finite degree.
No selected finite degree replaces the union.

C01–C04 use the original hierarchy, inclusions, slab action and
`A.Laws.cap`. The positional derivative and operator regularity clauses are
not separately invoked in those four producer bodies. Those clauses remain
available for the later reconstruction tasks.

Sources: [Corners], [Union], [Stage].

## 2. Positive complex-time evolution from the original bounded heat step

The original `V.flow.E t` is a self-adjoint contraction for every
nonnegative real time `t`. It obeys the semigroup law, is strongly
continuous at zero, and commutes with the transverse unitary translations
`V.flow.U`. The chamber supplies its action on every complete future word.

### 2.1 The real contraction acts on every finite word sum

In `OS.Flow`, the native `p` is a finite complex linear combination of
complete future words. Its original vector is `V.GNS.stems p`, and
`timed V.GNS t p` translates every word in that sum by the nonnegative
time `t`. The upstream `correl` bound makes their norms bounded over all
`t`. With the proof's native `c` equal to the supremum of those norms,
\[
\begin{aligned}
 \|\mathrm{timed}(V.\mathrm{GNS},t,p)\|^2
 &=
 \left|\left\langle V.\mathrm{GNS.stems}(p),
       \mathrm{timed}(V.\mathrm{GNS},2t,p)\right\rangle\right|\\
 &\le \|V.\mathrm{GNS.stems}(p)\|\,c,\\
 0\le c&\le\sqrt{\|V.\mathrm{GNS.stems}(p)\|\,c},\\
 c^2&\le\|V.\mathrm{GNS.stems}(p)\|\,c.
\end{aligned}
\]
For `c=0` the contraction bound is immediate. For `c>0`, division by
`c` gives the same bound:
\[
 \|\mathrm{timed}(V.\mathrm{GNS},t,p)\|
 \le c\le\|V.\mathrm{GNS.stems}(p)\|.
\]
The original `by_bound` extension therefore gives a bounded operator on the
entire chamber Hilbert space, with norm at most one. Transverse translations
are isometries by the corresponding complete-word Gram identity. The actual
`Dynamics.implement` proof verifies the semigroup and commuting identities
on every word and extends them by density. The original continuous
correlations and the uniform operator bound give strong continuity on the
whole space.

The upstream all-word `correl` estimate and the Hilbert-completion extension
are retained suppliers; the immediate contraction and chamber-assembly
proofs are read here.

### 2.2 The bounded positive-step calculus

The source proves positivity from the exact square identity
\[
 V.\mathrm{flow}.E(t)
 =
 V.\mathrm{flow}.E(t/2)\,V.\mathrm{flow}.E(t/2).
\]
Consequently every complex spectral value of `V.flow.E t` is a real
`r` with
\[
 0\le r\le1.
\]
Here `r` is the scalar spectral value used in `Heat.Rows.at_root`.
The upper bound follows from the contraction norm. The trivial Hilbert-space
case is handled separately in that proof.

The original `V.flow.F z` is the continuous functional calculus of
`V.flow.E 1` with scalar function `r ↦ r^z`, on the right half-plane
`0 < z.re`. The scalar function is continuous also at `r = 0`:
the real part of the exponent is positive. At that spectral point its value
is zero. At `r > 0`,
\[
 |r^z|=r^{\operatorname{Re}z}\le1.
\]
The functional calculus therefore gives
\[
 \|V.\mathrm{flow}.F(z)\|\le1,
 \qquad
 V.\mathrm{flow}.F(z+w)
 =
 V.\mathrm{flow}.F(z)\,V.\mathrm{flow}.F(w)
 \quad
 (\operatorname{Re}z>0,\ \operatorname{Re}w>0).
\]
The scalar product identity is checked at `r = 0` as well as at positive
`r`. In the following formulas, the star is the Hilbert-space adjoint and
the bar is complex conjugation. The source also proves
\[
 V.\mathrm{flow}.F(z)^*
 =
 V.\mathrm{flow}.F(\overline z),
 \qquad
 V.\mathrm{flow}.F(z)V.\mathrm{flow}.U(x)
 =
 V.\mathrm{flow}.U(x)V.\mathrm{flow}.F(z).
\]

Operator-norm analyticity is established inside this half-plane.
The scalar evaluation maps separate the space of continuous functions on the
spectrum. `Analysis.lift_weak` derives the vector Cauchy formula by commuting
each such continuous linear functional through the genuine circle integral.
Here and in subsequent complex formulas, `i` is the imaginary unit:
\[
 (2\pi i)\,f(z+w)
 =
 \oint_{|u-z|=r}(u-z-w)^{-1}f(u)\,du
 \qquad (|w|<r).
\]
The functions, center `z`, displacement `w` and radius `r` in this formula
are those of the native `lift_weak` proof. A closed circle lies inside its
open analytic domain. Separation gives the vector equality; the vector
Cauchy series then proves norm analyticity. Continuous functional calculus
transports it to `V.flow.F`.

### 2.3 Agreement with every positive real heat time

For positive integers `p,n`, the original real semigroup identities are
\[
 \bigl(V.\mathrm{flow}.E(1/n)\bigr)^n
 =
 V.\mathrm{flow}.E(1),
 \qquad
 \bigl(V.\mathrm{flow}.E(1/n)\bigr)^p
 =
 V.\mathrm{flow}.E(p/n).
\]
Functional calculus on the spectrum of `V.flow.E(1/n)` uses
\[
 (r^n)^{p/n}=r^p
 \qquad(0\le r\le1)
\]
to prove
\[
 V.\mathrm{flow}.F(p/n)=V.\mathrm{flow}.E(p/n).
\]

For a fixed `t > 0`, `Heat.Extend.roots_heat` uses its native sequence
\[
 p(n)=\lfloor t(n+1)\rfloor+1,
 \qquad
 r(n)=\frac{\lfloor t(n+1)\rfloor+1}{n+1}.
\]
Its exact bounds are
\[
 t\le r(n)\le t+\frac1{n+1},
 \qquad r(n)>0,
 \qquad \lim_{n\to\infty}r(n)=t.
\]
Norm continuity of `V.flow.F` at the interior point `t` and strong
continuity of `V.flow.E` give, for every vector, the same limit. Hence
\[
 \boxed{V.\mathrm{flow}.F(t)=V.\mathrm{flow}.E(t)\quad(t>0).}
\]
No operator-norm continuity at the boundary time zero is used.

Sources: [Flow], [Dynamics], [Rows], [Extend], [Weak].

## 3. Centered insertions on the complete original union

`Small.bar p` is the original linear map from `S.Union` to bounded
operators on `V.H`. Its width `p` is nonnegative, and every use in the
continuation has `0 < p < 1`.

For a label `v` of original degree `d`, C01 constructs
\[
 B.\mathrm{bar}(p)\bigl(S.\mathrm{pin}(d,v)\bigr)
 =
 A.\mathrm{place}(p+p)
 \bigl[(\operatorname{position}(0,p),
        (d,S.\mathrm{representative}(d,v)))\bigr].
\]
The insertion sits strictly inside the slab of width `2p`, at clearance
`p` from each boundary.

The source's `spectators p x y` is the entire reflected left word followed
by the entire right word translated forward by `2p`. For arbitrary complete
future words `x,y`, `inner_quotient` identifies the matrix element of this
centered operator with the original `S.useAt T` correlation of the inserted
label and all those spectators.

The centered insertion lies between the two full words. Thus all positions
are distinct. Linearity follows from the original head-slot multilinearity
of that entire correlation. Compatibility across degrees follows from
`P.Inclusions T` on the same all-spectator correlation.

`C01.op_ext` first extends equality of these matrix elements over every
finite linear combination of left words, then uses the dense whole-word
span, and finally extends equality from all right words to all right
Hilbert vectors. It proves equality of the
whole bounded operators. Applying `P.uniqueLift` therefore produces
`B.bar p` on all of `S.Union`.

At width zero, the local existence proof uses the zero linear map as a
witness. The later classical choice retains only the stated positive-width
contract, which is vacuous at zero; it asserts no particular value for the
chosen `B.bar 0`. Every continuation use has positive width.

### 3.1 The exact one-insertion power

The original slab price is
\[
 \mathrm{Spread.radius}(C,A,w,r)
 =
 C^{|w|}
 \left(\frac{|w|}{r}\right)^{A|w|}.
\]
Here `C,A` are its native cap parameters, `w` the complete word and `r` its
buffer clearance. For the centered one-insertion word, `|w|=1` and `r=p`,
so the complete cap becomes
\[
 C^1(1/p)^{A\cdot1}=Cp^{-A}.
\]
Consequently, for each original union label, `B.rated` supplies
\[
 \exists\, C>0,\ A\in\mathbb N,\quad
 \forall\,p\in(0,1),\qquad
 \|B.\mathrm{bar}(p)v\|\le Cp^{-A}.
\]
The constants may depend on the label. The source makes no uniform
all-arity assertion here.

Sources: [C01], [Tall], [Slabs], [Union].

## 4. The exact width identities

The original complex-time interval and bounded propagation operator are
`Small.interval` and `Small.rip`:
\[
 \mathrm{interval}(z,t)=-iz-t,
 \qquad
 \mathrm{rip}(z,t,x)
 =
 V.\mathrm{flow}.F(-iz-t)\,
 V.\mathrm{flow}.U(\mathrm{bufferF}(x)).
\]
`bufferF(x)` is the original transverse translation by the full spatial
point `x`. Therefore
\[
 \operatorname{Re}(-iz-t)=\operatorname{Im}z-t,
 \qquad
 t<\operatorname{Im}z
 \Longrightarrow
 \|\mathrm{rip}(z,t,x)v\|\le\|v\|.
\]

For `p>0` and `u\ge0`, the complete slab identities
`Ground.stretches` and `Ground.crossing` give
\[
 \boxed{
 B.\mathrm{bar}(p+u)v
 =
 V.\mathrm{flow}.E(u)\,
 B.\mathrm{bar}(p)v\,
 V.\mathrm{flow}.E(u).
 }
\]
Both factors arise from the added slab widths.

For `u>0` and `4(p+u)<\operatorname{Im}z`,
\[
 -iz-2p
 =
 u+\bigl(-iz-2(p+u)\bigr)+u,
\]
and each required complex evolution parameter has positive real part.
The complex semigroup law, agreement at real heat times and commuting
transverse translations give
\[
 \boxed{
 \mathrm{rip}(z,2p,x)
 =
 V.\mathrm{flow}.E(u)\,
 \mathrm{rip}(z,2(p+u),x)\,
 V.\mathrm{flow}.E(u).
 }
\]

### 4.1 Every insertion is retained in the recursion

The native `trainB` is the full recursive vector of insertions.
`Fin.tail` below removes the first slot only to state that exact recursion:
\[
\begin{aligned}
 B.\mathrm{trainB}(p,0,z,x,v,Z,X)
 &=V.\omega,\\
 B.\mathrm{trainB}(p,n+1,z,x,v,Z,X)
 &=
 \mathrm{rip}(z(0)-Z,2p,x(0)-X)\,
 B.\mathrm{bar}(p)v(0)\\
 &\quad\cdot
 B.\mathrm{trainB}
 \bigl(p,n,\mathrm{Fin.tail}\,z,\mathrm{Fin.tail}\,x,
       \mathrm{Fin.tail}\,v,z(0),x(0)\bigr).
\end{aligned}
\]
The original base point variables are `Z,X`; `z,x,v` contain every
time, spatial point and label.

The vacuum is `V.omega = V.GNS.plant(air)`, the empty-word vector.
The chamber action on the empty word gives
\[
 V.\mathrm{flow}.E(u)V.\omega=V.\omega.
\]
Use this at arity zero. At the next arity, insert the two boxed identities
and the induction hypothesis:
\[
\begin{aligned}
 &V.\mathrm{flow}.E(u)\,
 B.\mathrm{trainB}(p+u,n+1,z,x,v,Z,X)\\
 &=
 V.\mathrm{flow}.E(u)\,
 \mathrm{rip}(z(0)-Z,2(p+u),x(0)-X)\,
 V.\mathrm{flow}.E(u)\,
 B.\mathrm{bar}(p)v(0)\\
 &\quad\cdot
 V.\mathrm{flow}.E(u)\,
 B.\mathrm{trainB}
 \bigl(p+u,n,\mathrm{Fin.tail}\,z,\mathrm{Fin.tail}\,x,
       \mathrm{Fin.tail}\,v,z(0),x(0)\bigr)\\
 &=
 \mathrm{rip}(z(0)-Z,2p,x(0)-X)\,
 B.\mathrm{bar}(p)v(0)\,
 B.\mathrm{trainB}
 \bigl(p,n,\mathrm{Fin.tail}\,z,\mathrm{Fin.tail}\,x,
       \mathrm{Fin.tail}\,v,z(0),x(0)\bigr)\\
 &=B.\mathrm{trainB}(p,n+1,z,x,v,Z,X).
\end{aligned}
\]
The hypotheses retain all pairwise ordered gaps
`4(p+u)<\operatorname{Im}(z(j)-z(i))` and every required initial gap from
`Z`. The vector identity is for the whole original Hilbert space.

The native `matrix` places the first bar immediately after the vacuum
bra and uses the complete tail `trainB`. Moving the remaining real heat
factor to the vacuum bra by self-adjointness gives
\[
 B.\mathrm{matrix}(p+u,n,z,x,v)
 =
 B.\mathrm{matrix}(p,n,z,x,v).
\]
For any two admissible positive widths, order them, write the larger as the
smaller plus their nonnegative difference, and use this identity. The equal
width case is immediate. This is the actual `Slice.same` proof.

### 4.2 The purely imaginary slice is the original table

For increasing real heights `y`, the source's condition `enough y p` is
\[
 0<p<1,\qquad
 4p<y(j)-y(i)\quad\text{for every }i<j.
\]
For additional initial height `Y` with `4p<y(i)-Y`, `train_pure` constructs
one complete future word `f`. Here its native `v : Fin n → S.Tag` supplies
each tag's degree and field as its first and second entries. It satisfies
\[
 f.\mathrm{val}
 =
 \mathrm{carry}\bigl(\mathrm{script}(x,y,v),
                    -\operatorname{position}(X,Y+p)\bigr).
\]
Here `script` is C02's complete original word formed from all labels'
original representatives. Its vector is exactly
\[
 B.\mathrm{trainB}
 \bigl(p,n,iy,x,
       (i\mapsto S.\mathrm{pin}((v(i)).1,(v(i)).2)),iY,X\bigr)
 =
 V.\mathrm{GNS.plant}(f).
\]
The displayed map retains every original tag slot.

At each step the complex propagation becomes the positive real heat time
`y(0)-Y-2p`. The exact translated position calculation is
\[
 -\operatorname{position}(x(0),y(0)-p)
 +\operatorname{position}(x(0)-X,0)
 +\operatorname{position}(0,y(0)-Y-2p)
 =
 -\operatorname{position}(X,Y+p).
\]
Thus no insertion changes its relative position.

The vacuum matrix element and original translation invariance yield
\[
 B.\mathrm{matrix}
 \bigl(p,n,iy,x,
       (i\mapsto S.\mathrm{pin}((v(i)).1,(v(i)).2))\bigr)
 =
 S.\mathrm{useAt}\,T\,(\mathrm{place}(x,y))\,v.
\]
At arity zero, both sides are the original empty-word value `1`.

Sources: [C02], [Tall], [Compress], [Core], [Mixture], [Schwinger].

## 5. One width for the complete multilinear continuation

The native domains are
\[
\begin{aligned}
 \mathrm{east}(n)
 &=\{y:\mathrm{Fin}\,n\to\mathbb R:
                  i<j\Longrightarrow y(i)<y(j)\},\\
 \mathrm{strict}(n)
 &=\{z:\mathrm{Fin}\,n\to\mathbb C:
                  \operatorname{Im}z\in\mathrm{east}(n)\}.
\end{aligned}
\]
Both are open. Their definitions also apply at arity zero and one.

For every strict `z`, C03 chooses one width `p` satisfying
`lit z p`, the preceding positive-width and gap conditions on its imaginary
heights. The choice depends on the whole time configuration. It is shared by
every label in the entire multilinear map and by every spatial argument.
The source builds that multilinear map by the complete `trainB` recursion.

For fixed admissible `p`, strict inequalities persist on a neighborhood.
The original `V.flow.F` is operator-norm analytic inside its half-plane;
`V.flow.U` is strongly continuous and norm-preserving. These facts give:

- joint continuity in all complex times and real spatial points;
- complex differentiability in all time variables;
- multilinearity on every slot of `S.Union`.

`Slice.same` identifies the chosen-width expression with this fixed-width
expression throughout the neighborhood. Thus no regularity of the width
selection itself is needed.

The resulting native `F : Waves S` obeys, at every strict time,
\[
 F.F(n,z,x,v)=B.\mathrm{matrix}(p,n,z,x,v)
 \quad\text{for every admissible }p.
\]
It satisfies `F.Region T`, including the exact imaginary-slice identity
from the previous section. Source values assigned outside `strict n` are
not part of this analytic assertion.

### 5.1 The full polynomial boundary price

For each of the finitely many labels, write `Q(i)>0` and `d(i)` for the
constants in the native C03 proof obtained from `B.rated(v(i))`:
\[
 \|B.\mathrm{bar}(p)v(i)\|\le Q(i)p^{-d(i)}.
\]
Fix `0<k\le1`, and assume the original `broad y k` condition
\[
 k\le y(j)-y(i)\quad(i<j).
\]
The native choice `p = logD k` is exactly
\[
 p=k/8,\qquad
 0<p\le1/8<1,\qquad
 4p=k/2<k\le y(j)-y(i).
\]
Each propagation factor has norm at most one, so induction over the entire
recursive vector gives
\[
 \|B.\mathrm{trainB}(p,n,z,x,v,Z,X)\|
 \le
 \left(\prod_{i:\mathrm{Fin}\,n}\|B.\mathrm{bar}(p)v(i)\|\right)
 \|V.\omega\|.
\]
For the complete matrix element,
\[
\begin{aligned}
 |F.\mathrm{restricted}(v,y,x)|
 &\le
 \|V.\omega\|^2
 \prod_{i:\mathrm{Fin}\,n}Q(i)(k/8)^{-d(i)}\\
 &=
 \|V.\omega\|^2
 \left(\prod_{i:\mathrm{Fin}\,n}Q(i)8^{d(i)}\right)
 k^{-\sum_{i:\mathrm{Fin}\,n}d(i)}.
\end{aligned}
\]
The original empty-word normalization proves `\|V.\omega\|=1`.
C03's stated witness retains both vacuum norms and is valid even before that
simplification.

This is `F.Breathes`. Its native `m` is the displayed sum of degrees, and
its native `C` is the displayed nonnegative coefficient. Both depend on the
complete finite label tuple, and the estimate is uniform over all real
positions `x`. At arity zero the empty product is `1` and the empty sum
is `0`.

Sources: [C03], [Tall], [Contour], [Lift], [Schwinger].

## 6. Integrability and the exact tested Cauchy–Riemann sign

The source's `Joint n` is the full Schwartz test space on all `n` real
space-time positions. Its `F.psi` is the actual integral
\[
 F.\mathrm{psi}(v,y,f)
 =
 \int F.\mathrm{restricted}(v,y,x)f(x)\,dx.
\]
The native `restricted` uses the complex times
`time(x(i))+iy(i)` and the original spatial parts of `x`.

Around any `y\in\mathrm{east}(n)`, C04 obtains a fixed positive gap
clearance. The power bound then gives one bound on the whole correlation,
uniform in `x` and in a neighborhood of `y`. Multiplication by the integrable
Schwartz norm proves actual integrability. Dominated convergence proves
continuity with respect to every height in that neighborhood.

For the native real height direction `a`, `dawn a` is the full space-time
direction with those time increments and zero spatial increments.
The native `sliced` function is
\[
 z\longmapsto
 F.\mathrm{restricted}
 \bigl(v,y+\operatorname{Im}z\,a,\,
          x+\operatorname{Re}z\,\mathrm{dawn}(a)\bigr).
\]
Its complex times are exactly
\[
 \mathrm{shift}(x,y)+z\,a,
\]
and its spatial arguments are unchanged. It is holomorphic whenever the
shifted heights remain ordered. Therefore
\[
 \frac{d}{dt}F.\mathrm{restricted}(v,y+ta,x)
 =
 i\,\mathrm{lineDeriv}_{\mathrm{dawn}(a)}
       F.\mathrm{restricted}(v,y+ta,x).
\]

C04 chooses a single closed complex disc of positive radius `r`, valid for
all real `x` and for all base heights in a neighborhood. The uniform
correlation bound `C` and the one-variable Cauchy estimate give
\[
 \left|
 \mathrm{lineDeriv}_{\mathrm{dawn}(a)}
 F.\mathrm{restricted}(v,u,x)
 \right|
 \le C/r.
\]
The same `r` works under the full noncompact position integral. Hence the
height derivative is dominated by `(C/r)|f(x)|`.

Differentiation under the integral, followed by the original real
integration-by-parts theorem, gives
\[
\begin{aligned}
 \frac{d}{dt}F.\mathrm{psi}(v,y+ta,f)
 &=
 \int i\,
 \mathrm{lineDeriv}_{\mathrm{dawn}(a)}
 F.\mathrm{restricted}(v,y+ta,x)\,f(x)\,dx\\
 &=
 -i\int
 F.\mathrm{restricted}(v,y+ta,x)\,
 \mathrm{lineDeriv}_{\mathrm{dawn}(a)}f(x)\,dx\\
 &=
 F.\mathrm{psi}(v,y+ta,\mathrm{clock}(a)f).
\end{aligned}
\]
Here `clock(a)` is precisely the original continuous Schwartz operator
`-i\,\mathrm{lineDeriv}_{\mathrm{dawn}(a)}`.
The required three integrability statements are established before applying
integration by parts. This proves `F.Lines` for every joint Schwartz test,
without a compact-support restriction.

Sources: [C04], [Ridge].

## 7. Exact finite Taylor identity and an integrable boundary remainder

The native `sunrise n` consists of all nondecreasing height tuples, allowing
equal heights. The native `rate n` is `i ↦ i.val`. For `y` in that closed
ordered cone and `t>0`,
\[
 y+t\,\mathrm{rate}(n)\in\mathrm{east}(n),
 \qquad
 t\le
 (y(j)+t\,j)-(y(i)+t\,i)\quad(i<j).
\]
This gives a common linear gap `t` along the auxiliary interior direction.

The original `moves j` is the `j`-fold continuous Schwartz operator
`clock(rate n)`, with `moves 0` equal to the identity.
The native Taylor coefficient is
\[
 \mathrm{coal}(t,j)=\frac{(-t)^j}{j!}.
\]
For every interior base height, the tested derivative identity gives
\[
\begin{aligned}
 \frac{d}{dt}\mathrm{coal}(t,j+1)
 &=-\mathrm{coal}(t,j),\\
 \frac{d}{dt}
 F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),\mathrm{moves}(j)f)
 &=
 F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),\mathrm{moves}(j+1)f).
\end{aligned}
\]
Term-by-term cancellation in the complete finite Taylor sum yields
\[
\begin{aligned}
 &\frac{d}{dt}
 \sum_{j=0}^{m}
 \frac{(-t)^j}{j!}
 F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),\mathrm{moves}(j)f)\\
 &\qquad=
 \frac{(-t)^m}{m!}
 F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),\mathrm{moves}(m+1)f).
\end{aligned}
\]
There are no omitted lower-order terms. At `t=0`, the finite sum equals
`F.psi(v,y,f)`. Integration over `[0,1]` therefore gives the exact native
`desired` formula:
\[
\begin{aligned}
 F.\mathrm{desired}(v,m,y,f)
 &=
 \sum_{j=0}^{m}\frac{(-1)^j}{j!}
 F.\mathrm{psi}(v,y+\mathrm{rate}(n),\mathrm{moves}(j)f)\\
 &\quad-
 \int_0^1\frac{(-t)^m}{m!}
 F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),\mathrm{moves}(m+1)f)\,dt,\\
 F.\mathrm{desired}(v,m,y,f)&=F.\mathrm{psi}(v,y,f)
 \qquad(y\in\mathrm{east}(n)).
\end{aligned}
\]

### 7.1 Exact power cancellation

The native `weight f` is the full `L^1` norm of the Schwartz test:
\[
 \mathrm{weight}(f)=\int|f(x)|\,dx.
\]
It is continuous in the Schwartz topology. From `F.Breathes`, for
`0<t\le1`,
\[
 |F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),f)|
 \le C\,t^{-m}\,\mathrm{weight}(f).
\]
Thus the native `wind` integrand satisfies
\[
\begin{aligned}
 |F.\mathrm{wind}(v,m,y,f,t)|
 &=
 \left|\frac{(-t)^m}{m!}
 F.\mathrm{psi}(v,y+t\,\mathrm{rate}(n),\mathrm{moves}(m+1)f)\right|\\
 &\le
 \frac{t^m}{m!}\,C\,t^{-m}
 \mathrm{weight}(\mathrm{moves}(m+1)f)\\
 &=
 \frac{C}{m!}\,
 \mathrm{weight}(\mathrm{moves}(m+1)f)\\
 &\le C\,\mathrm{weight}(\mathrm{moves}(m+1)f).
\end{aligned}
\]
The last inequality is the precise bound retained by `Breath.expense`.
It is independent of `t` and of the entire nondecreasing base height tuple.
The measure of `(0,1]` is `1`, so this is an integrable remainder bound.

For every fixed `t>0`, the shifted heights remain in the open ordered cone,
where `F.Along` applies. Dominated convergence therefore proves continuity
of `desired` on all of `sunrise n`. Together with its exact equality to
`psi` on `east n`, this gives a limit along the entire ordered domain.
There is no restriction on the ratios of the vanishing gaps.

Sources: [Ridge], [Breath].

## 8. The boundary is a continuous distribution on every joint test

The source's explicit `toll` is
\[
 \mathrm{toll}(f,C,m)
 =
 C\sum_{j=0}^{m}\frac1{j!}\,
      \mathrm{weight}(\mathrm{moves}(j)f)
 +
 C\,\mathrm{weight}(\mathrm{moves}(m+1)f).
\]
Every `moves j` is continuous on the full Schwartz space, and `weight` is
continuous. Hence `toll` is continuous and vanishes at the zero test.
The previous calculation gives
\[
 |F.\mathrm{desired}(v,m,y,f)|\le\mathrm{toll}(f,C,m)
 \qquad(y\in\mathrm{sunrise}(n)).
\]

At the boundary tuple `y=0`, `Osc.seeks` defines the native `W.W n v` by
this limit. Additivity and complex homogeneity in `f` follow by taking the
limit of the actual integrals, whose summands are integrable. The continuous
bound by `toll` proves continuity of that linear functional at zero and
hence everywhere. Thus it is a tempered distribution.

The same limit argument proves multilinearity in every original label
slot. Separate choices of `m,C` for different tuples cause no ambiguity:
each gives the limit of the same function along a nontrivial filter.
The nontriviality is proved by the explicit approach
`y+t\,rate(n)` with `t↓0`.

The result is the complete native `Surface S`, with
\[
 \boxed{
 \lim_{\substack{u\to0\\u\in\mathrm{east}(n)}}
 \int F.\mathrm{restricted}(v,u,x)f(x)\,dx
 =
 W.W(n,v)(f)
 }
\]
for every arity, every complete finite tuple in `S.Union` and every joint
Schwartz test `f`. Actual integrability at every strictly ordered height is
part of this conclusion.

For each fixed ordered profile `y` and positive `\varepsilon`,
`\varepsilon y` remains strictly ordered. Therefore the same distribution
also satisfies
\[
 \lim_{\varepsilon\downarrow0}
 \int F.\mathrm{restricted}(v,\varepsilon y,x)f(x)\,dx
 =
 W.W(n,v)(f).
\]
This is the native implication `NonTangentialFree → Opens`.

The scalar order `m` is finite for each fixed complete label tuple.
The argument proves testwise convergence on the whole joint Schwartz
space; it does not assert convergence in a norm on the distribution space.

Sources: [Osc], [Ridge], [Contour].

## 9. Uniqueness for the same hierarchy and original labels

The source compares two contours continuing the same `T` on `S.Union`.
It does not identify the unselected table with a selected character table.

In `ordered_eq`, `f,g` are the two scalar holomorphic functions on strict
times. They agree at every purely imaginary ordered tuple. For a fixed
strict `z`, the native one-complex-variable path is
\[
 Z(c)(i)
 =
 i\,\operatorname{Im}z(i)
 +
 c\,\operatorname{Re}z(i).
\]
The native height path is
\[
 y(t)(i)=\operatorname{Im}z(i)+t\,\operatorname{Re}z(i).
\]
Strict ordering is open, so there is `r>0` for which `|t|<r` keeps `y(t)`
ordered. The whole strip `|\operatorname{Im}c|<r` maps into strict times.
This strip is open and connected, and includes both `c=0` and `c=1`.

For `c=it` near zero,
\[
 Z(it)=i\,y(t).
\]
The given imaginary-slice equality therefore supplies an accumulating set
of equality points for `f\circ Z` and `g\circ Z` inside this strip.
The one-variable identity theorem yields equality at `c=1`, where
`Z(1)=z`. This proves equality at every strict time.

For arbitrary original union labels, `P.joint` places the entire finite
tuple in one original degree. The two `Region.roots` identities then give
the required imaginary-slice equality. Thus `waves_eq` identifies the
complete multilinear maps on strict times.

Finally, `surface_eq` takes the original ordered profile `rate n`.
For every positive `\varepsilon`, the two tested integrals agree by
`waves_eq`. Both `Opens.profile` limits exist for every joint test.
Uniqueness of the scalar limit proves
\[
 Y.\mathrm{world}=Z.\mathrm{world}
\]
as complete multilinear distribution-valued surfaces.

This includes arities zero and one. It does not compare arbitrary values
stored outside strict times. It also does not assert equality of the
original and selected phase surfaces.

Sources: [Unique], [Union], [Contour].

## 10. Actual consumers, retained field-theory obligations

`Integrated.reconstructionArcs` binds `cA,cB,cC,cD` to the actual
`Work.C01.answer` through `Work.C04.answer`. `BOUNDARY.Stage.rhythm`
calls those producers in that order. `Rhythm.opens` calls
`Waves.jointly`, and `Stage.contour` returns the resulting
`Contour.From T`.

`Stage.at_contour` additionally works with an already specified
`B.From T`. It constructs one original rhythm, compares its waves with
the prescribed waves on all strict times, transfers the complete growth
estimate, runs C04 on those prescribed waves, and identifies the boundary
surface by `surface_eq`. The result upgrades that same contour to the
all-ordered-height boundary statement.

The unselected and selected pantries are constructed separately from the
same original `Materializes` data. Their strict-time and boundary
distributions are therefore produced on the same original union, with
their respective hierarchy values.

The source's `Spec.Relativistic` subsequently requires three clauses:

1. the original contour is from `S`;
2. the selected contour is from `α.ensemble α.atPoint`;
3. an actual Wightman system realizes the selected contour.

The first two use the construction above. The third additionally needs the
later C-chain. Its exact `Wightman.Realizes` fields include the common
invariant dense word domain, continuous test dependence, the adjoint-pair
identity, the full word expectation, spacelike commutation, faithful label
detection, Poincaré covariance, the actual momentum measure with forward
support, and uniqueness of translation-invariant vectors.

The native `FieldCore` contains the same field obligations except the last
uniqueness clause. `Stage.establishing` produces it even for the unselected
hierarchy. `Compatible.vacuum` obtains the final uniqueness clause using
the selected chamber's `UniqueHeat`. That selection input is not required
by C01–C04 or by the joint boundary proof.

The following remain explicit boundaries of this unit:

- the complete original hierarchy, slab `AllCopy` and common-label
  inclusion suppliers, as tracked in the earlier units;
- the upstream all-word `correl` estimate and Hilbert-completion extension
  used by the real-time chamber construction; its immediate contraction,
  assembly and bounded positive-step continuation are read directly;
- the standard continuous functional calculus, scalar Cauchy estimates,
  vector Cauchy series, dominated integration, integration by parts and
  identity-theorem libraries;
- C05–C09 Fourier support and Poincaré covariance;
- C10–C21 full tube and local exchange producers;
- C22–C29 joint heat-vector limits, common word-domain construction,
  faithfulness and field realization;
- the separate selected-phase uniqueness input and final same-witness
  assembly.

Sources: [Integrated], [Theatre], [Stage], [Closed], [System], [FieldCore].

No formal replay stage is advanced by this source-level derivation.

## Pinned source links

The source registry binds the exact files and selected declaration locations
in both pinned copies. Links below refer to the committee copy.

[Corners]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Corners.lean
[Union]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Union.lean
[Stage]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/BOUNDARY/Stage.lean
[Flow]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Flow.lean
[Dynamics]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Dynamics.lean
[Rows]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Heat/Rows.lean
[Extend]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Heat/Extend.lean
[Weak]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Analysis/Weak.lean
[C01]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C01.lean
[C02]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C02.lean
[C03]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C03.lean
[C04]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/C04.lean
[Tall]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Fields/Tall.lean
[Slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean
[Compress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ground/Compress.lean
[Core]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Core.lean
[Mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean
[Schwinger]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Schwinger.lean
[Contour]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Boundary/Contour.lean
[Lift]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Heat/Lift.lean
[Ridge]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Ridge.lean
[Breath]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Breath.lean
[Osc]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Shift/Osc.lean
[Unique]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/BOUNDARY/Unique.lean


[Integrated]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integrated.lean

[Theatre]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Theatre.lean

[Closed]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Spec/Closed.lean

[System]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Fields/System.lean

[FieldCore]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/BOUNDARY/Core.lean
