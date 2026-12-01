# Complete-word derivatives and stress laws in every character table

Status: bounded reconstruction of `Work.B09.answer` and the complete
`Core`, `Differential` and `Shell` proofs. The result transports the original
inclusions, derivative labels and integrated stress identities to every
table with the supplied character readings. The original norm-regular
spread, hierarchy, local identities and resolution retain their producers.

Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028`. Standalone comparison:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

Author: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
Human operator: Li Botao. Task: `october-pure-reproduction`, issue 112.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.

## 1. One placement for the complete configuration and entire window

The source tables are `S,T : Table L`, with `L` the original register of
complete labels. The chamber `V` and bounded slab
family `A : Spread V` belong to `S`. Its complete Hilbert operator space is
`V.H.Op`. The source `Points n` is the Euclidean space of all positions,
and `conf n` requires pairwise distinct positions. The source token
`S.Tag` consists of its grade and one element of that original grade's
`S.Field`. No different field system is chosen for this transfer.

The source displacement `s : E4`, in the original four-dimensional
Euclidean spacetime, and nonnegative width `D` are fixed in
each local argument. The exact definitions in `Work.B09.Core` are

\[
\begin{aligned}
\operatorname{InsideTimes}(s,D,y)
&\Longleftrightarrow\quad
0<(y+s)(\operatorname{timeAxis})<D,\\
\operatorname{Padded}(s,D,x)
&\Longleftrightarrow\quad
D>0,\quad x\in\operatorname{conf}n,\quad
\forall i,\ \operatorname{InsideTimes}(s,D,x_i).
\end{aligned}
\tag{1.1}
\]

For any full raw-label tuple `v`, `Padded.slab` gives

\[
\operatorname{Slab}
  (\operatorname{timeAxis},D,
    \operatorname{carry}(\operatorname{realize}(v,x),s)).
\tag{1.2}
\]

Here `carry` translates every position of the complete ordered word and
retains all its labels. `carry_realize` identifies (1.2) with placement at
`Points.across s x`.

The source `exists_padded` fits both a finite distinct configuration `x`
and any compact set `K` inside the same strict slab. Its proof takes time
bounds `a,b` for `K ∪ range x.ofLp`. In this proof only, those letters are
real time bounds. Its local real width and displacement are

\[
d=\max(0,b+1-a)+1,\qquad
D=\langle d,\ d\ge0\rangle,\qquad
s=(1-a)\operatorname{basis}(\operatorname{timeAxis}).
\tag{1.3}
\]

For every position `y` in that union,

\[
1\le y(\operatorname{timeAxis})+1-a
\le b+1-a
\le d-1<d.
\tag{1.4}
\]

Thus `D>0`, all positions of `x` are padded, and every point of `K` lies
strictly inside the same translated time interval. `Padded.near` retains
this fixed `s,D` on a neighborhood of `x` by openness of distinctness and
the finitely many strict inequalities. Later `K` is the entire
`tsupport χ`, the closure of the set where the original window `χ` is
nonzero. [Common placement][core]

The source `Ward.expose t` is the raw token
`⟨t.1,S.representative t.1 t.2⟩`. Its exact identity is
`S.classTokens (Ward.expose t)=t`, by the original `S.rep`. The source's
`middle` is precisely

\[
\operatorname{middle}(A,s,D,v,x)
=A.\operatorname{place}D\,
 \bigl(\operatorname{carry}
   (\operatorname{realize}(\operatorname{Ward.expose}\circ v,x),s)\bigr).
\tag{1.5}
\]

It is an operator on all of `V.H`. In (1.5), `v` is a complete tuple of
`S.Tag` labels. Its parameter dependence is the original placement
composed with the affine translation `Points.across s`, whose derivative
is the identity on the full configuration space. For a source
`P : DiffPlan S`, the original inclusion and derivative maps, the theorem
`middle_diff` uses `A.Laws P.regular` on the strict open slab to obtain
real Fréchet differentiability of this full operator-valued map.
[Original label evaluation][plants] [Norm-regular slab input][slabs]

## 2. A continuous linear evaluator on the entire raw operator space

In `has_evaluator` the source parameter `P` is the resolution
`P : A.Resolution`. Fix one of its character indices `i` and suppose
`P.Out` and `P.receives T i`. The latter equality concerns every complete
distinct word at every valid slab placement.

The source local `B` is the underlying complex subspace of `A.algebra`
inside the already constructed `V.VacuumOp`, the space of bounded
operators on the original heat-fixed space `V.D`. The source local `f` is
`P.character i` regarded as a continuous complex-linear functional on
`B`; continuity is exactly `P.Out.values i`. The pinned Hahn–Banach
theorem provides a bounded complex-linear `g` on `V.VacuumOp` with

\[
g|_B=f,\qquad \|g\|=\|f\|.
\tag{2.1}
\]

The proof then uses its original bounded linear map `c` from `V.H.Op`
to `V.VacuumOp`, the fixed map already used by the source's `Spread.atom`
construction. In the next identity `h` is the source proof that the
translated whole word lies in the slab. Definitionally,

\[
c\!\left(A.\operatorname{place}D(\operatorname{carry}(w,s))\right)
=\bigl(A.\operatorname{slot}
        (\operatorname{carry}(w,s),D,h)\bigr).\operatorname{val}.
\tag{2.2}
\]

The original `c` uses the fixed heat subspace's inclusion and its original
adjoint map exactly as in `atom`. This unit retains that existing
construction; it introduces no new subspace or field operation. The
source evaluator is

\[
\varphi=g\circ c:
V.H.\operatorname{Op}\longrightarrow_{\mathbb C}^{\rm continuous}\mathbb C.
\tag{2.3}
\]

Only continuous complex linearity of this extension is used outside
`A.algebra`. No multiplicativity, positivity or norm-one conclusion for
the extension is asserted. The underlying Hahn–Banach existence theorem
is an explicitly pinned library input. [Evaluator construction][core]
[Actual atom and character contract][mixture] [Pinned extension][hahnbanach]

For any `Padded s D x` and full `S.Tag` tuple `v`, put the source whole
word `w=realize (Ward.expose ∘ v) x`. Its actual chain of equalities is

\[
\begin{aligned}
S.\operatorname{useAt}T\,x\,v
&=T.\operatorname{expect}w\\
&=P.\operatorname{character}i
 \left(A.\operatorname{slot}
   (\operatorname{carry}(w,s),D,h)\right)\\
&=g\!\left(c\!\left(
   A.\operatorname{place}D(\operatorname{carry}(w,s))\right)\right)\\
&=\varphi\bigl(\operatorname{middle}(A,s,D,v,x)\bigr).
\end{aligned}
\tag{2.4}
\]

This is the source predicate `Evaluates T A φ`. The first equality is
the definition of `S.useAt T` through the original representatives.
It does not require `T.respects S` at this point. The second equality is
the complete-word `receives` contract; the third is the extension's
agreement on the original algebra. The same `φ` works for every valid
shift, width, arity, complete tuple and configuration.

## 3. Testing the complete operator before evaluation

The source `tester V l r`, for arbitrary complete positive words `l,r`,
is the continuous complex-linear functional on a full bounded operator
`X`, the operator argument used in `tester_ext`:

\[
\operatorname{tester}(V,l,r)(X)
=\langle V.\operatorname{GNS.plant}l,\,
          X(V.\operatorname{GNS.plant}r)\rangle_{\mathbb C}.
\tag{3.1}
\]

The operator acts on the right vector. The inner product is conjugate
linear in the left vector. `tester_ext` first extends equality of (3.1)
to all finite sums in the left vector, retaining the conjugated
coefficients. Density determines the output on each complete right word;
`V.GNS.by_bud` then determines the bounded operator on all of `V.H`.

The source full exterior word is

\[
\operatorname{exterior}(s,D,l,r)
=\operatorname{carry}\!\left(
  \operatorname{reflect}(l,\operatorname{timeAxis})
  \mathbin{++}\operatorname{raised}(\operatorname{timeAxis},D,r),
  -s\right).
\tag{3.2}
\]

The source `++` is ordered concatenation. Reflection keeps reversed
order and the complete reflected-label action. For every position in
(3.2), shifting it by `s` puts it either strictly below time zero or
strictly above `D`. Consequently `exterior_not_inside` excludes it from
the entire open slab, independently of the middle word.

For every valid translated middle word `w`, `matrix_of_placed` proves
both full distinctness and the exact complete-word equality

\[
\begin{aligned}
&\operatorname{distinct}
 \bigl(w\mathbin{++}\operatorname{exterior}(s,D,l,r)\bigr),\\
&\operatorname{tester}(V,l,r)
 \left(A.\operatorname{place}D(\operatorname{carry}(w,s))\right)\\
&\hspace{12mm}=
S.\operatorname{expect}
 \bigl(w\mathbin{++}\operatorname{exterior}(s,D,l,r)\bigr).
\end{aligned}
\tag{3.3}
\]

The proof starts with the complete Gram word
`reflect l ++ entering h r`. A permutation puts it into
`carry (w ++ exterior s D l r) s`, and the unselected hierarchy's
translation invariance removes the common shift. Both complete external
words are retained.

For a distinguished first insertion, the source `spectators` is

\[
\operatorname{spectators}(s,D,x,q,l,r)
=\operatorname{realize}
  (\operatorname{Ward.expose}\circ q,\operatorname{Points.tail}x)
 \mathbin{++}\operatorname{exterior}(s,D,l,r).
\tag{3.4}
\]

In `matrix_at_center` the source local `v` is this entire word.
For any complete `S.Tag` label `t` it proves

\[
\begin{aligned}
&\operatorname{Points.cons}
 (x_0,\operatorname{positions}v)\in\operatorname{conf}(v.\operatorname{length}+1),\\
&\operatorname{tester}(V,l,r)
 \bigl(\operatorname{middle}
   (A,s,D,\operatorname{Fin.cons}(t,q),x)\bigr)\\
&=S.\operatorname{useAt}S\,
 \bigl(\operatorname{Points.cons}(x_0,\operatorname{positions}v)\bigr)
 \bigl(\operatorname{Fin.cons}
       (t,S.\operatorname{classTokens}\circ\operatorname{tokens}v)\bigr).
\end{aligned}
\tag{3.5}
\]

The original `Ward.exact_table` and `sends_back` justify the complete
class evaluation on the right. This is the common all-exterior identity
used to establish operator equalities below. [Exact matrix tests][core]
[Class readback][plants]

## 4. Same-field inclusions and derivatives

From this section onward `P : DiffPlan S` is the source differential
plan. Suppose first that `P.Inclusions S` holds. For its source
`hde : d≤e`, `B : S.Field d`, all spectator labels `q` and distinct
configuration `x`, choose `s,D` once with `exists_padded` and empty `K`.
Use (3.5) on both head labels and then the original inclusion identity.
The two complete operator insertions have the same `tester V l r`
value for every `l,r`. Thus

\[
\begin{aligned}
&\operatorname{middle}
 (A,s,D,\operatorname{Fin.cons}(\langle e,P.\operatorname{rise}(hde)B\rangle,q),x)\\
&\quad=
\operatorname{middle}
 (A,s,D,\operatorname{Fin.cons}(\langle d,B\rangle,q),x).
\end{aligned}
\tag{4.1}
\]

Apply the same `φ` in (2.4). This is exactly `P.Inclusions T` on the
original `S.Field` labels.

Now suppose `hp : A.Laws P`. Fix the source `v=Fin.cons ⟨d,B⟩ q` and
spacetime direction `a : Axis`. The source `Analysis.D u f x` is the full
real Fréchet derivative applied to the source position direction `u`.
The affine translation in (1.5) has
identity derivative. The source
positional law on the original raw representative gives

\[
\begin{aligned}
&\operatorname{Analysis.D}
 (\operatorname{Points.direction}(0,a))
 \bigl[\operatorname{middle}
   (A,s,D,\operatorname{Fin.cons}(\langle d,B\rangle,q))\bigr](x)\\
&\quad=
\operatorname{middle}
 (A,s,D,\operatorname{Fin.cons}
   (\langle d+1,P.\operatorname{deriv}(d,a)B\rangle,q),x).
\end{aligned}
\tag{4.2}
\]

At the changed raw token the exact cancellation is

\[
P.\operatorname{deriv}(d,a)
 \bigl(S.\operatorname{project}d
       (S.\operatorname{representative}d\,B)\bigr)
=P.\operatorname{deriv}(d,a)B.
\tag{4.3}
\]

Every other complete token is unchanged. The fixed width and shift remain
valid on one neighborhood by `Padded.near`. Equation (2.4) therefore
gives equality of germs there. Restricting the continuous complex-linear
`φ` to real scalars, the chain rule and (4.2) yield

\[
\begin{aligned}
&\operatorname{Analysis.D}
  (\operatorname{Points.direction}(0,a))
  [y\mapsto S.\operatorname{useAt}T\,y
     (\operatorname{Fin.cons}(\langle d,B\rangle,q))](x)\\
&=\varphi\!\left(
  \operatorname{Analysis.D}(\operatorname{Points.direction}(0,a))
  [\operatorname{middle}(A,s,D,v)](x)\right)\\
&=S.\operatorname{useAt}T\,x\,
  \bigl(\operatorname{Fin.cons}
    (\langle d+1,P.\operatorname{deriv}(d,a)B\rangle,q)\bigr).
\end{aligned}
\tag{4.4}
\]

This proves `Evaluates.derivatives`, namely `P.Derivatives T`. It
differentiates the genuine norm-regular full operator family with one
fixed placement. It neither differentiates a placement choice nor assumes
the derivative identity of `T` in advance. [Exact differential transfer][differential]

## 5. The entire window and every added spectator

For the source `x : Points (n+1)`, the predicate `Table.Window x χ` is

\[
\begin{gathered}
\operatorname{ContDiff}\mathbb R\,\infty\,\chi,\qquad
\operatorname{HasCompactSupport}\chi,\\
\chi=1\ \text{on a neighborhood of }x_0,\qquad
x_{i+1}\notin\operatorname{tsupport}\chi\quad(i:\operatorname{Fin}n).
\end{gathered}
\tag{5.1}
\]

Choose the common `s,D` in (1.3) with `K=tsupport χ`. In particular,
every point of the whole window support satisfies `InsideTimes s D`.
For the full `spectators` word (3.4), each original tail point lies
outside `tsupport χ` by (5.1), and each added exterior point lies outside
it by (3.2). The same smoothness, compact support and central germ are
unchanged. Therefore `window_extends` gives the exact predicate

\[
\operatorname{Window}
 \bigl(\operatorname{Points.cons}
  (x_0,\operatorname{positions}
   (\operatorname{spectators}(s,D,x,q,l,r))),\chi\bigr)
\tag{5.2}
\]

for every complete pair `l,r`. This proves the original window condition,
including exclusion from the support of `χ` itself. [Window contract][stress]
[Complete spectator extension][shell]

The source `u : E4 → ℂ` is any continuous multiplier. Its shell
`weight` is

\[
\operatorname{weight}(\chi,a,u,y)
=\bigl(\operatorname{Analysis.D}(\operatorname{basis}a)\chi(y)
        :\mathbb C\bigr)\,u(y),
\tag{5.3}
\]

where the real derivative is included in `ℂ` by the original real-to-complex
map. If `χ` is constant on a neighborhood of `y`, its full Fréchet
derivative is zero on a neighborhood there. Thus `weight_vanish` proves

\[
\chi\text{ locally constant at }y
\quad\Longrightarrow\quad
y\notin\operatorname{tsupport}
       (\operatorname{weight}(\chi,a,u)).
\tag{5.4}
\]

In particular `weight_within` gives

\[
\operatorname{tsupport}(\operatorname{weight}(\chi,a,u))
\subseteq\operatorname{tsupport}\chi.
\tag{5.5}
\]

By the central germ in (5.1), `x₀` is outside the left side of (5.5);
the remaining positions are outside it by (5.1) and (5.5).
Consequently, whenever `y` lies in that weight support, it is different
from every position of `x`. The complete enlarged configuration
`Points.cons y x` is distinct. It lies in the same strict slab because
`y∈tsupport χ` and `x` was already padded. This is exactly
`padded_shell`:

\[
y\in\operatorname{tsupport}(\operatorname{weight}(\chi,a,u))
\quad\Longrightarrow\quad
\operatorname{Padded}(s,D,\operatorname{Points.cons}(y,x)).
\tag{5.6}
\]

## 6. Genuine operator-valued shell integrals

For any full `q : Fin (n+2) → S.Tag`, the operator-valued integrand
in `shell_integrable` is

\[
y\longmapsto
\operatorname{weight}(\chi,a,u,y)\,
\operatorname{middle}(A,s,D,q,\operatorname{Points.cons}(y,x)).
\tag{6.1}
\]

Scalar multiplication here is the usual complex scalar multiplication
of the complete bounded operator.

On the closed support of the weight, (5.6) supplies a valid slab.
`middle_diff` supplies norm continuity of the operator insertion, and
smoothness of `χ` supplies continuity of its derivative. Thus (6.1)
is norm continuous at those points. Outside that weight support the
weight is identically zero in a neighborhood, so (6.1) is identically
the zero operator there, including near every potential collision.
No value or continuity of an invalid unweighted insertion is needed.

The support of (6.1) is contained in the compact `tsupport χ` by
(5.5). The source continuous-compact-support theorem therefore proves
Bochner integrability in the full Banach space `V.H.Op`. This is a
norm-integrable operator-valued function, not just a family of
integrable matrix elements. The underlying completeness and Bochner
integration library remain explicit inputs. [Operator integrability][shell]

The source definition is

\[
\begin{aligned}
&\operatorname{integrated}(A,\chi,a,u,s,D,q,x)\\
&\quad=\int_{E4}
 \operatorname{weight}(\chi,a,u,y)\,
 \operatorname{middle}
  (A,s,D,q,\operatorname{Points.cons}(y,x))\,dy.
\end{aligned}
\tag{6.2}
\]

For any source continuous complex-linear functional `f : V.H.Op →L[ℂ] ℂ`,
suppose its value on valid middle insertions is the source function
`k(y)`. Then `pushed` gives the exact equality

\[
\begin{aligned}
&f\bigl(\operatorname{integrated}(A,\chi,a,u,s,D,q,x)\bigr)\\
&\quad=\int_{E4}
       \operatorname{weight}(\chi,a,u,y)\,k(y)\,dy.
\end{aligned}
\tag{6.3}
\]

The proof first commutes the continuous linear functional with the
already integrable operator function. On the weight support it uses the
valid-configuration equality by (5.6); outside it both weighted values
are zero. This establishes pointwise equality of the weighted
integrands, hence the almost-everywhere equality required by the
integral. The only agreement required of `k` is on valid configurations.
Both `tester V l r` and the same character evaluator `φ` satisfy this
interface. [Exact push-through][shell] [Pinned integral theorem][integral]

## 7. Translation stress identity before and after the evaluator

The source `J : S.Stress` supplies its original grade-four stress labels.
The source `Y d b` maps `S.Field d` linearly to `S.Field (d+1)`;
the source `Z d g` is its grade-preserving rotation action. These
names are those of the generic `Evaluates.flux` theorem. Assume the
original `Table.StressLaws S J Y Z` and `S.Hierarchy`.

Fix the complete source configuration `x`, spectator tuple `q`,
window `χ`, direction `b` and source field `B : S.Field d`. In the
translation proof its labels and operator integrals are exactly

\[
\begin{aligned}
t&=\langle d,B\rangle,\qquad
v=\langle d+1,Y(d,b)B\rangle,\\
U(a)&=\operatorname{integrated}
 \bigl(A,\chi,a,(y\mapsto1),s,D,
       \operatorname{Fin.cons}
       (\langle4,J(a,b)\rangle,\operatorname{Fin.cons}(t,q)),x\bigr).
\end{aligned}
\tag{7.1}
\]

For every full external pair `l,r` the source local data are

\[
\begin{aligned}
E&=\operatorname{spectators}(s,D,x,q,l,r),\\
x'&=\operatorname{Points.cons}(x_0,\operatorname{positions}E),\\
q'&=S.\operatorname{classTokens}\circ\operatorname{tokens}E.
\end{aligned}
\tag{7.2}
\]

By `matrix_at_center`, `x'` is distinct; by (5.2), the same `χ` is a
valid window for `x'`. The complete `matrix_on_shell` and (6.3) give

\[
\begin{aligned}
\operatorname{tester}(V,l,r)(U(a))
&=\int_{E4}
 \bigl(\operatorname{Analysis.D}(\operatorname{basis}a)\chi(y)
         :\mathbb C\bigr)\\
&\quad\cdot S.\operatorname{useAt}S\,
   (\operatorname{Points.cons}(y,x'))\\
&\quad\qquad
   \bigl(\operatorname{Fin.cons}
    (\langle4,J(a,b)\rangle,\operatorname{Fin.cons}(t,q'))\bigr)\,dy.
\end{aligned}
\tag{7.3}
\]

Apply the original translation shell law with these complete
spectators. Its sign and finite sum are exactly

\[
\begin{aligned}
&\operatorname{tester}(V,l,r)
  \left(-\sum_{a:\operatorname{Axis}}U(a)\right)\\
&\quad=S.\operatorname{useAt}S\,x'\,
       (\operatorname{Fin.cons}(v,q'))\\
&\quad=\operatorname{tester}(V,l,r)
  \bigl(\operatorname{middle}
        (A,s,D,\operatorname{Fin.cons}(v,q),x)\bigr).
\end{aligned}
\tag{7.4}
\]

The source finite sum retains all original spacetime directions;
no field label has been expanded into components. Equality for every
complete external pair and `tester_ext` give the full operator identity

\[
-\sum_{a:\operatorname{Axis}}U(a)
=\operatorname{middle}(A,s,D,\operatorname{Fin.cons}(v,q),x).
\tag{7.5}
\]

Now apply `φ`, using only continuous complex linearity, (2.4) and
(6.3). The exact target identity is

\[
\begin{aligned}
&-\sum_{a:\operatorname{Axis}}\int_{E4}
 \bigl(\operatorname{Analysis.D}(\operatorname{basis}a)\chi(y)
       :\mathbb C\bigr)\\
&\qquad\cdot S.\operatorname{useAt}T\,
  (\operatorname{Points.cons}(y,x))
  \bigl(\operatorname{Fin.cons}
   (\langle4,J(a,b)\rangle,\operatorname{Fin.cons}(\langle d,B\rangle,q))\bigr)\,dy\\
&\quad=S.\operatorname{useAt}T\,x\,
  \bigl(\operatorname{Fin.cons}(\langle d+1,Y(d,b)B\rangle,q)\bigr).
\end{aligned}
\tag{7.6}
\]

This is `Table.StressLaws.translation` for `T`, with the original
`S` field labels throughout. [Original shell definition][stress]
[Whole operator transfer][shell]

## 8. Rotation stress identity about the same center

The source `Ortho.Skew` is the original real antisymmetric-matrix
rotation-generator space: `M4` is `Matrix Axis Axis ℝ`, and
`skewSpace` requires `star g.val = -g.val`, equivalently
`g.val.transpose = -g.val`. For the source `g : Ortho.Skew`, the
continuous multiplier in the rotation proof is the original

\[
u(b)(y)=
\bigl(\operatorname{M4.move}(g.\operatorname{val},y-x_0)(b)
      :\mathbb C\bigr).
\tag{8.1}
\]

It is continuous because `M4.move g.val` is the original linear action.
The source now sets `v=⟨d,Z d g B⟩` and

\[
U(a,b)=\operatorname{integrated}
 \bigl(A,\chi,a,u(b),s,D,
   \operatorname{Fin.cons}
    (\langle4,J(a,b)\rangle,\operatorname{Fin.cons}(t,q)),x\bigr).
\tag{8.2}
\]

Use exactly the full `E,x',q'` from (7.2). The distinguished position
of `x'` remains `x₀`. Thus the original angular multiplier
`M4.move g.val (y-x₀) b` is unchanged when the external words are added.
The same integrability, push-through and original rotation shell law
give, before character evaluation,

\[
-\sum_{a:\operatorname{Axis}}\sum_{b:\operatorname{Axis}}U(a,b)
=\operatorname{middle}
 (A,s,D,\operatorname{Fin.cons}(\langle d,Z(d,g)B\rangle,q),x).
\tag{8.3}
\]

Applying the same `φ` yields

\[
\begin{aligned}
&-\sum_{a:\operatorname{Axis}}\sum_{b:\operatorname{Axis}}\int_{E4}
 \Bigl(
  \operatorname{Analysis.D}(\operatorname{basis}a)\chi(y)\,
  \operatorname{M4.move}(g.\operatorname{val},y-x_0)(b)
  :\mathbb C\Bigr)\\
&\qquad\cdot S.\operatorname{useAt}T\,
   (\operatorname{Points.cons}(y,x))
   \bigl(\operatorname{Fin.cons}
    (\langle4,J(a,b)\rangle,\operatorname{Fin.cons}(\langle d,B\rangle,q))\bigr)\,dy\\
&\quad=S.\operatorname{useAt}T\,x\,
  \bigl(\operatorname{Fin.cons}(\langle d,Z(d,g)B\rangle,q)\bigr).
\end{aligned}
\tag{8.4}
\]

The product inside the complex inclusion is a real product; the source
uses `Complex.ofReal_mul` to identify it with the product in `weight`.
Both negative signs and all original spacetime contractions are retained.
There is no shifted center, omitted exterior, or extra contact
contribution. Equations (7.6) and (8.4) are the complete conclusion
`Table.StressLaws T J Y Z` of `Evaluates.flux`. [Rotation transfer][shell]

## 9. The actual B09 output and its remaining suppliers

`Work.B09.answer` obtains one evaluator for the chosen source index
using `has_evaluator hP (hg.threads i)`. In the following display `X` is
the original algebra object named `R` in that proof and `X` in
`Bid.Looms`. The source returns exactly

\[
\begin{gathered}
X.\operatorname{derivatives}.\operatorname{Inclusions}(T),\\
X.\operatorname{derivatives}.\operatorname{Derivatives}(T),\\
\operatorname{StressLaws}
 \bigl(T,X.\operatorname{energy},
        X.\operatorname{derivatives}.\operatorname{deriv},
        X.\operatorname{turns}.\operatorname{lie}\bigr).
\end{gathered}
\tag{9.1}
\]

The original `Locals.injection` and `Locals.charges` supply the unselected inclusion
and stress identities; `A.Laws` supplies norm-regularity and the
positional derivative identity. The evaluator requires the resolution's
character continuity and exact complete-word reading. The direct B09
proof does not separately use its `Steady` or `Theme` arguments, the
character table's own smoothness, reverse null inclusion, or a
unique-heat premise. [Exact B09 answer][b09] [Original local contracts][closed]

In the actual `Bid.Looms` proof, B09 is invoked for every source index.
Its inclusion and derivative fields are passed to B10 and into
`Scripts.incl` and `Scripts.deriv`. Its stress field becomes
`Scripts.fluxes`. B13 supplies the later character spread, and B02 uses
these derivative identities with that very spread. Thus the transfer
fills the character-derivative input of B02 without assuming it.
[Actual assembly order][market] [Character service contracts][phase]

All statements in (9.1) use the original `S.Field` labels read in `T`
through `S.useAt T`. They do not identify the null spaces of the two
tables. The original all-exterior inclusion, derivative and stress
producers, the unselected B02 regularity proof, the original atom and
resolution construction, and the actual character-table production
remain explicit upstream boundaries. The Hahn–Banach and Bochner
library theorems are pinned and their direct contracts and proof bodies
have been read; their underlying functional-analysis libraries are not
reproved here.

No original source, build target or replay concurrency was changed.
No additional Lean command was run for this unit. Its source registry
checks local file identity and declaration tokens only; it does not
certify formal replay or the entire transitive proof closure.

[core]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B09/Core.lean
[differential]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B09/Differential.lean
[shell]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B09/Shell.lean
[b09]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/B09.lean
[plants]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ward/Plants.lean
[slabs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Slabs.lean
[mixture]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Phase/Mixture.lean
[stress]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Euclid/Stress.lean
[closed]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Spec/Closed.lean
[market]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Market.lean
[phase]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Org/Phase.lean
[hahnbanach]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/Analysis/Normed/Module/HahnBanach.lean
[integral]: https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean
