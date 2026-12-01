# Exact E01 counting and E04 whole-field maxima, with the physical E03 kernels

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Committee source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
Original source:
`OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit expands the complete direct bodies of `Work.E01`,
`Work.E03`, and `Work.E04`. It closes the named E01 counting and E04
maximum boundary left in the local nonlinear and unhit-gauge notes,
at the precise `Teller.Funds` hypotheses below. The E03 supplier is
included because E04 requires its actual transported kernel bounds.
The supplied path and tower estimates, and the nonlinear suppliers of
`Pressure.qdc`, retain their separate analytic obligations.
Source-body inspection and the exact-token registry are separate from
Lean compilation.

## 1. The full domain and order of choices

The source variables are `G : Gauge`, `c,f : Side`,
`S : StepData c f`, `T : Tube G S`, `F : Forest S.ratio`,
`A : Stores S`, `U : Config G f`, `k : S.Choices`, and
`V : Config G c`. The blocking step satisfies
\[
f.\mathrm{val}=c.\mathrm{val}\,S.\mathrm{patch}.L.\mathrm{val}.
\]
The real scale variable is `x`; `W` is the source noise threshold
multiplier. The tag array `k` is the actual frame and predictor
array. [StepData and prediction][block] · [Patch parameters][patch] No summation over tags or forest families occurs here.

For `P : Teller G`, the statement `P.Serves L W Q` means
\[
\begin{gathered}
\text{for all sufficiently large }x,\quad
\forall c,f,S,T,F,A,U,k,V,\\
S.\mathrm{patch}.L=L,\qquad
100(1+\operatorname{radiusB}(x))\leq c.\mathrm{val},\\
P.\mathrm{Funds}(S,T),\qquad
\operatorname{SliceSet}(S,F,U),\qquad
\operatorname{Plot}(A,U,k,V,x,W)\\
\Longrightarrow Q(S,T,F,A,x,U,k,V).
\end{gathered}
\]
Thus its scale threshold is chosen before the live periods, fields,
tags, forest and stores. Its literal slice premise is
\[
\forall e\in F.\mathrm{trunks},\qquad U(e)=1.
\]
The direct E01/E03/E04 proofs do not change this forest or the fields.
[Full live/Serves definitions][seeds]

The source `P` fixes `bind,top,below,j,η,C`, with \(\eta>0\).
The complete `Funds` record is
\[
\begin{aligned}
S.\mathrm{kernel}&=P.\mathrm{bind},&
S.\mathrm{patch}.J&=P.j,\\
S.\mathrm{patch}.\mathrm{Branches}(P.\mathrm{bind},G),\qquad&
T.R.\mathrm{Deep}(P.\eta,P.C,P.j-2),\\
T.\mathrm{low}&=P.\mathrm{below}.\mathrm{clip},&
T.\mathrm{high}&=P.\mathrm{top}.\mathrm{clip},
\end{aligned}
\]
together with
\[
\begin{gathered}
\exists a,b:\mathbb R,\quad
T.\mathrm{up}.\mathrm{Bounds}
 (P.\mathrm{top}.\mathrm{clip},P.\mathrm{top}.\mathrm{width},
  P.\mathrm{top}.\mathrm{paths},a),\\
T.\mathrm{down}.\mathrm{Bounds}
 (P.\mathrm{below}.\mathrm{clip},P.\mathrm{below}.\mathrm{width},
  P.\mathrm{below}.\mathrm{paths},b),\\
\exists H,H':\operatorname{Bed},\quad
\operatorname{Attached}(H,T.\mathrm{up}),\quad
\operatorname{Attached}(H',T.\mathrm{down}),\\
\operatorname{Towers.Roll}
 (S,H,H',T.R,T.\mathrm{high},T.\mathrm{low}).
\end{gathered}
\]
Here \(a,b,H,H'\) are the original existential binders of `Funds`.
In E03 only the first three `Deep` strip clauses are used.
In E04 the relevant `Bounds` input is its actual row budget.
The other clauses remain present in the caller's `Funds` record.
[Funds][seeds] · [Towers and their prices][stacks]

The exact order of choices is:

| Source contract | Fixed first | Output chosen next | Subsequent parameters | Output record |
|---|---|---|---|---|
| E01 | \(G,P,\delta>0\) | \(N:\mathbb N\) | \(L,\ W>0\), then the scale tail | All five Payments and all three MacroStore conclusions of §5 |
| E03 | \(G,P\) | \(A>0\) | \(L,W\), with the actual producer valid at every scale | The complete Allowance record of §6 |
| E04 | A supplied E03, then \(G,P\) | \(A>0\) | \(L,W\), then the scale tail | Both LaneCounts and Maximum of §10 |

E03 and E04 do not require \(W>0\) in their contracts.
All their output constants are chosen before \(L,W\).
The eventual scale threshold may depend on the fixed \(L,W\).
[Exact E01/E03/E04 contracts][energy]

## 2. Records, thresholds, and actual local tests

The source scale functions are
\[
\begin{aligned}
\operatorname{radiusB}(x)&=\left\lceil(\log x)^2\right\rceil_{\mathbb N},\\
\operatorname{betaF}(G,x,L)&=x+G.\mathrm{slopeConstant}\log L.\mathrm{val},\\
\operatorname{temp}(x)&=(\sqrt{x})^{-1}
                   \exp((\log(\log x))^2),\\
\operatorname{fiery}(G,x,L)&=
                  \operatorname{temp}(\operatorname{betaF}(G,x,L)),\\
\operatorname{largeT}(G,x,L)&=
        \bigl((\sqrt{\operatorname{betaF}(G,x,L)})^{-1}\bigr)^{98/100},\\
\operatorname{till}(x)&=
        \left\lfloor\frac{\operatorname{radiusB}(x)}{100000}\right\rfloor.
\end{aligned}
\]
The divisions in natural-valued radii below are integer divisions;
the displayed floors make this explicit. All fractional powers used
in the limiting calculations are evaluated on the eventually positive
\(\operatorname{betaF}\) tail. [Scale definitions][seeds]

`A.costs` is a finite set of fine faces, `A.aisles` a finite set of
coarse bonds, and `A.flags` a finite set of coarse sites.
For the source face or bond \(p\),
\[
\begin{aligned}
\operatorname{startPos}(S,p)
 &=S.\mathrm{ratio}.\mathrm{parent}\bigl(\operatorname{touched}(p)\bigr),\\
\operatorname{pinPos}(p)
 &=\{p.1,p.1+\operatorname{step}(p.2)\},\\
A.\mathrm{place}
 &=\bigcup_{p\in A.\mathrm{costs}}\operatorname{startPos}(S,p)
   \ \cup\!
   \bigcup_{p\in A.\mathrm{aisles}}\operatorname{pinPos}(p)
   \ \cup A.\mathrm{flags},\\
A.\mathrm{dome}(b)&=\operatorname{halo}(b,A.\mathrm{place}),\\
A.\mathrm{shares}&=
       \#A.\mathrm{costs}+\#A.\mathrm{aisles}+\#A.\mathrm{flags}.
\end{aligned}
\]
The first line denotes the finite-set image, as in the source.
\(\operatorname{halo}(b,D)\) consists of sites whose source torus
\(\operatorname{separation}\) from some site of \(D\) is at most \(b\).
This separation is the centered torus maximum distance; it does not
replace the length of a covering-lattice path.
[Stores][seeds] · [Halo][support] · [Torus distance][site]

The full-field charges are
\[
\begin{aligned}
\operatorname{toll}(U,p)
 &=G.\mathrm{chord}(\operatorname{faceValue}(U,p)),\\
\operatorname{wire}(Q,V,b)
 &=G.\mathrm{chord}(V(b)Q(b)^{-1}),
\end{aligned}
\]
where \(Q:\operatorname{Config}(G,c)\) is the original argument of
`wire`, and will be \(S.\mathrm{prediction}(U,k)\) in applications.
For \(p:\operatorname{Cell}(c)\),
\[
\begin{aligned}
A.\mathrm{outs}(x)
 &=\{p:p.1\in A.\mathrm{dome}(2\operatorname{radiusB}(x))\},\\
A.\mathrm{tides}(V,x,\delta)
 &=\{p\in A.\mathrm{outs}(x):\delta<\operatorname{toll}(V,p)\}.
\end{aligned}
\]
The actual spent stores retain precisely
\[
\begin{aligned}
(A.\mathrm{spend}(U,Q,V,x)).\mathrm{costs}
 &=\{p\in A.\mathrm{costs}:
      \operatorname{largeT}(G,x,S.\mathrm{patch}.L)
           <\operatorname{toll}(U,p)\},\\
(A.\mathrm{spend}(U,Q,V,x)).\mathrm{aisles}
 &=\{b\in A.\mathrm{aisles}:
      \operatorname{largeT}(G,x,S.\mathrm{patch}.L)
           <\operatorname{wire}(Q,V,b)\},\\
(A.\mathrm{spend}(U,Q,V,x)).\mathrm{flags}&=\varnothing.
\end{aligned}
\]
The hit set is
\[
\begin{aligned}
A.\mathrm{hit}(U,Q,V,x)
 =\{p\in A.\mathrm{outs}(x):\
 p.1\in
 (A.\mathrm{spend}(U,Q,V,x)).\mathrm{dome}
   (\lfloor4\operatorname{radiusB}(x)/5\rfloor)\}.
\end{aligned}
\]
The strict inequalities in `spend` and `tides` are retained.
[Actual spend and hit][seeds] · [Charges][rows] · [Wire][cost]

The hypothesis \(\operatorname{Plot}(A,U,k,V,x,W)\) gives four
pointwise requirements in \(A.\mathrm{dome}(5\operatorname{radiusB}(x))\):

- If the dome meets \(\operatorname{startPos}(S,p)\), then
  \[
  \begin{aligned}
  p\in A.\mathrm{costs}
   &\Longrightarrow
      \operatorname{fiery}(G,x,S.\mathrm{patch}.L)/4
        \leq\operatorname{toll}(U,p),\\
  p\notin A.\mathrm{costs}
   &\Longrightarrow
      \operatorname{toll}(U,p)
        \leq\operatorname{fiery}(G,x,S.\mathrm{patch}.L)/2.
  \end{aligned}
  \]
- If the dome meets \(\operatorname{pinPos}(b)\), then
  \[
  \begin{aligned}
  b\in A.\mathrm{aisles}
   &\Longrightarrow W\operatorname{fiery}(G,x,S.\mathrm{patch}.L)
       \leq\operatorname{wire}(S.\mathrm{prediction}(U,k),V,b),\\
  b\notin A.\mathrm{aisles}
   &\Longrightarrow
    \operatorname{wire}(S.\mathrm{prediction}(U,k),V,b)
      \leq2W\operatorname{fiery}(G,x,S.\mathrm{patch}.L).
  \end{aligned}
  \]
- At every site \(i\) in the dome,
  \(i\in A.\mathrm{flags}\) if and only if
  \(i\in\operatorname{RG.flags}(\operatorname{temp}(x),V)\).
- At every such \(i\), the actual frame tag obeys
  \[
  0<S.\mathrm{patch}.\mathrm{frameMass}
  \bigl(S.\mathrm{kernel},
       \operatorname{expandAt}(S.\mathrm{ratio}.\mathrm{embed}(i),U),
       k.1(i)\bigr).
  \]

The frame condition is local, with the actual \(k\); it is not a
global positive-likelihood assumption. [Plot][seeds]

## 3. E01: exact macro multiplicities and finite-volume geometry

### 3.1 The exact macro-charge identity

For the source coarse site \(x:\operatorname{Site}(c)\), which is a
local binding in this subsection rather than the real scale parameter,
\[
\operatorname{macroR}(S.\mathrm{patch})
 =(S.\mathrm{patch}.J+7)S.\mathrm{patch}.L.\mathrm{val}.
\]
The source \(\operatorname{port}(S,x,U)\) sums the face charges in the
complete cover box of that radius, after expanding \(U\) at
\(S.\mathrm{ratio}.\mathrm{embed}(x)\). A face is included only when
all visits of its square lie in that cover box.

For \(b:\operatorname{Cell}(f)\),
\[
\begin{aligned}
\operatorname{mcharge}(S,x,b)
=\#\{z\in\operatorname{box}(\operatorname{macroR}(S.\mathrm{patch})):\quad&
 \operatorname{wrap}(f,z)+S.\mathrm{ratio}.\mathrm{embed}(x)=b.1,\\
&\forall i\in
 \operatorname{visits}(z,\operatorname{square}(b.2.\mathrm{val}.1,b.2.\mathrm{val}.2)),\
 i\in\operatorname{box}(\operatorname{macroR}(S.\mathrm{patch}))\}.
\end{aligned}
\]
The two ordered axes are the literal subtype fields
\(b.2.\mathrm{val}.1,b.2.\mathrm{val}.2\). The exact identity is
\[
\boxed{\operatorname{port}(S,x,U)
 =\sum_{b:\operatorname{Cell}(f)}
       \operatorname{mcharge}(S,x,b)\operatorname{toll}(U,b).}
\]
The proof groups a finite sum over cover locations and plaquette
types by its actual torus face. This identity holds even if different
cover locations wrap to the same face. The multiplicity is not
discarded. [mcharge][energy] · [port_charge][e01]

### 3.2 Precisely when one cover placement has multiplicity at most one

Under
\[
2\operatorname{macroR}(S.\mathrm{patch})<f.\mathrm{val},
\]
the complete macro box lies inside the centered injectivity window of
\(\operatorname{wrap}(f,\cdot)\). Consequently
\[
\operatorname{mcharge}(S,x,p)\leq1.
\]
The source proves this by injectivity on the same centered window
used to define \(\operatorname{lift}\); equality of wrapped locations
and cancellation of the fixed embedded center force equality of
the original cover locations. No such inequality is claimed without
the displayed period condition.
[mcharge_le_one][e01] · [wrap_injOn][site]

Positive multiplicity gives an actual \(z\) in the macro box and
therefore
\[
\operatorname{separation}
 (S.\mathrm{ratio}.\mathrm{embed}(x),p.1)
 \leq\operatorname{macroR}(S.\mathrm{patch}).
\]
The source coarsening inequalities are
\[
\begin{aligned}
2\operatorname{separation}
 (p.1,S.\mathrm{ratio}.\mathrm{embed}
                    (S.\mathrm{ratio}.\mathrm{parent}(p.1)))
 &\leq S.\mathrm{patch}.L.\mathrm{val},\\
S.\mathrm{patch}.L.\mathrm{val}\,
 \operatorname{separation}(x,y)
 &\leq
 \operatorname{separation}
  (S.\mathrm{ratio}.\mathrm{embed}(x),
   S.\mathrm{ratio}.\mathrm{embed}(y)).
\end{aligned}
\]
The triangle inequality now yields
\[
\begin{aligned}
&S.\mathrm{patch}.L.\mathrm{val}\,
 \operatorname{separation}
 (x,S.\mathrm{ratio}.\mathrm{parent}(p.1))\\
&\quad\leq
 \operatorname{macroR}(S.\mathrm{patch})
      +S.\mathrm{patch}.L.\mathrm{val}\\
&\quad=(S.\mathrm{patch}.J+8)S.\mathrm{patch}.L.\mathrm{val}.
\end{aligned}
\]
Since the blocking side is positive,
\[
\boxed{\operatorname{mcharge}(S,x,p)>0
 \Longrightarrow
 \operatorname{separation}
 (x,S.\mathrm{ratio}.\mathrm{parent}(p.1))
 \leq S.\mathrm{patch}.J+8.}
\]
[near/below][spend] · [mcharge_maps][e01]

The source local binding \(R=S.\mathrm{patch}.J+8\) then gives
\[
\begin{aligned}
\sum_{x:\operatorname{Site}(c)}
 \operatorname{mcharge}(S,x,p)
&\leq
\#\operatorname{halo}
   (R,\{S.\mathrm{ratio}.\mathrm{parent}(p.1)\})\\
&\leq(2R+1)^4.
\end{aligned}
\]
The first inequality uses both the support conclusion and
\(\operatorname{mcharge}\leq1\). The second is the torus halo bound,
which remains valid when the halo wraps.
[mcharge_count][e01] · [halo_size][fill]

### 3.3 Store and output counts, including every type

The source combinatorial types satisfy
\[
\#\operatorname{Axis}=4,\qquad
\#\operatorname{PlaqAxes}=\binom42=6.
\]
A square has at most four distinct touched sites, including its base.
Thus
\[
\begin{aligned}
\#A.\mathrm{place}
&\leq4\#A.\mathrm{costs}
      +2\#A.\mathrm{aisles}+\#A.\mathrm{flags}\\
&\leq4A.\mathrm{shares}.
\end{aligned}
\]
Coincident sites reduce these finite-set cardinalities; the records
in the three source lists still contribute separately to
\(A.\mathrm{shares}\). [Plaquette types][faces] · [place_card][e01]

For any finite \(s:\operatorname{Finset}(\operatorname{Cell}(c))\)
with \(i.1\in A.\mathrm{dome}(b)\) for every \(i\in s\),
\[
\begin{aligned}
\#s
&\leq\#\operatorname{halo}(b,A.\mathrm{place})\,
                 \#\operatorname{PlaqAxes}\\
&\leq4A.\mathrm{shares}(2b+1)^4\cdot6\\
&=\operatorname{volumePrice}(b)A.\mathrm{shares},
\end{aligned}
\]
where the source definition evaluates to
\[
\operatorname{volumePrice}(b)=24(2b+1)^4,\qquad
\operatorname{volumePrice}(2)=24\cdot5^4=15000.
\]
For the real scale \(x\), if \(\operatorname{radiusB}(x)\geq1\),
\[
4\operatorname{radiusB}(x)+1
   \leq5\operatorname{radiusB}(x),
\]
so
\[
\boxed{
\#A.\mathrm{outs}(x)
 \leq15000\,\operatorname{radiusB}(x)^4 A.\mathrm{shares}.}
\]
Since \(\lfloor4\operatorname{radiusB}(x)/5\rfloor
       \leq2\operatorname{radiusB}(x)\), the same calculation gives
\[
\boxed{
\#A.\mathrm{hit}(U,Q,V,x)
 \leq15000\,\operatorname{radiusB}(x)^4
       (A.\mathrm{spend}(U,Q,V,x)).\mathrm{shares}.}
\]
These are counts of complete faces, including their six plaquette
types. [dome_card, volumePrice_le, outs_card, hit_card][e01]

Finally \(\operatorname{Plot.precise}\) associates each stored flag
with an actual incident face whose toll exceeds \(\operatorname{temp}(x)\).
The face base is within separation \(2\) of the flag, so it belongs
to \(A.\mathrm{outs}(x)\) when \(\operatorname{radiusB}(x)\geq1\).
Hence
\[
A.\mathrm{flags}
 \subseteq\bigcup_{p\in A.\mathrm{tides}(V,x,\operatorname{temp}(x))}
             \operatorname{touched}(p),
\]
and
\[
\boxed{\#A.\mathrm{flags}
   \leq4\,\#A.\mathrm{tides}(V,x,\operatorname{temp}(x)).}
\]
[flag_count][e01]

## 4. E01: the scale margin and the actual large-input witness

### 4.1 Exact threshold comparison

For fixed \(G,L\),
\(\operatorname{betaF}(G,x,L)\longrightarrow+\infty\).
For positive \(s\), the source `largeT_eq` is
\[
\bigl((\sqrt{s})^{-1}\bigr)^{98/100}=s^{-49/100}.
\]
Thus
\[
\operatorname{largeT}(G,x,L)\longrightarrow0.
\]

The source numerical function
\[
\operatorname{Vac.Numbers.P}(s)=
             \exp((\log(\log s))^2)
\]
obeys, for every fixed real \(b\) and every \(p>0\),
\[
\operatorname{Vac.Numbers.P}(s)^b\leq s^p
\quad\text{for all sufficiently large }s.
\]
Its direct proof first obtains
\[
\frac{b(\log(\log s))^2}{\log s}\longrightarrow0
\]
from the squared-logarithm limit, and then exponentiates
\(b(\log(\log s))^2\leq p\log s\) on \(s>1\).
[monitor and cost][treasury]

For every fixed real \(m\), take the source exponent \(1/200\).
Eventually, for \(s=\operatorname{betaF}(G,x,L)>0\),
\[
m\leq s^{1/200},
\qquad
\operatorname{Vac.Numbers.P}(s)\leq s^{1/200}.
\]
Consequently
\[
\begin{aligned}
m\,\operatorname{fiery}(G,x,L)
&=m\,s^{-1/2}\operatorname{Vac.Numbers.P}(s)\\
&\leq s^{1/200}s^{-1/2}s^{1/200}\\
&=s^{1/200-100/200+1/200}\\
&=s^{-49/100}
 =\operatorname{largeT}(G,x,L).
\end{aligned}
\]
This is the exact `fiery_le` calculation; it is uniform over no
unbounded family of \(m,L\). Those variables are fixed before taking
the scale tail. [largeT_tendsto and fiery_le][e01]

### 4.2 The predictor receipt and its complete four-bond charge

The source `Pressure.qdc` supplies
\[
\begin{gathered}
\forall G,\ K:\operatorname{KernelChoices},\ j:\mathbb N,\quad
\exists C>0,\quad\forall c,f,S,U,V,x,t,\\
K=S.\mathrm{kernel},\qquad j=S.\mathrm{patch}.J,\qquad
\operatorname{usable}(S,U,x,t)\\
\Longrightarrow\quad
\forall p:\operatorname{PlaqAxes},\\
\operatorname{toll}(V,(x,p))
 \leq \operatorname{fuel}(S.\mathrm{prediction}(U,t),V,x,p)
     +\frac{C}{(S.\mathrm{patch}.L.\mathrm{val})^2}
                         \operatorname{port}(S,x,U).
\end{gathered}
\]
Here \(x\) is again its source site binder and \(t\) its tag binder.
The constant precedes the blocking side and all actual periods.
The full fuel is
\[
\begin{aligned}
\operatorname{fuel}(Q,V,x,p)
={}&\operatorname{wire}(Q,V,(x,p.\mathrm{val}.1))\\
 &+\operatorname{wire}
   (Q,V,(x+\operatorname{step}(p.\mathrm{val}.1),p.\mathrm{val}.2))\\
 &+\operatorname{wire}
   (Q,V,(x+\operatorname{step}(p.\mathrm{val}.2),p.\mathrm{val}.1))\\
 &+\operatorname{wire}(Q,V,(x,p.\mathrm{val}.2)).
\end{aligned}
\]
No branch or bond is averaged away. The preceding unhit-gauge unit
expands `planting → indicated → qdc`, including its actual
invertible gauge change and both native predictor branches. Here
that receipt is used on precisely the same \(U,k,V\).
[Predictor receipt][cost] ·
[Previously expanded gauge and predictor calculation](unhit_gauge_stitches_derivation.md)

### 4.3 Contradiction if an excessive coarse face has no spent input nearby

In the source `witnessed`, \(x:\mathbb R\) is the scale variable,
\(i:\operatorname{Cell}(c)\), and \(C>0\) is the qdc receipt.
Its assumptions include
\[
\begin{gathered}
S.\mathrm{patch}.J+8
 \leq\left\lfloor4\operatorname{radiusB}(x)/5\right\rfloor,\\
\operatorname{fiery}(G,x,S.\mathrm{patch}.L)/2
 \leq\operatorname{largeT}(G,x,S.\mathrm{patch}.L),\\
2W\operatorname{fiery}(G,x,S.\mathrm{patch}.L)
 \leq\operatorname{largeT}(G,x,S.\mathrm{patch}.L),\\
\operatorname{rate}(S.\mathrm{patch}.J,S.\mathrm{patch}.L,C)
      \operatorname{largeT}(G,x,S.\mathrm{patch}.L)\leq\delta.
\end{gathered}
\]
The original local bindings in this proof are
\[
Q=S.\mathrm{prediction}(U,k),\qquad
T=\operatorname{largeT}(G,x,S.\mathrm{patch}.L).
\]
Here \(T\) is the proof's scalar binding, not the `Tube` of §1.
For the source \(\operatorname{rate}\),
\[
\begin{aligned}
\operatorname{rate}(j,L,C)
 &=4+\frac{C}{(L.\mathrm{val})^2}
       \#\operatorname{box}((j+7)L.\mathrm{val})
       \#\operatorname{PlaqAxes}\\
 &=4+\frac{6C}{(L.\mathrm{val})^2}
                   (2(j+7)L.\mathrm{val}+1)^4.
\end{aligned}
\]
[rate and witnessed][e01] · [Exact box cardinality][fill]

Suppose \(i\in A.\mathrm{tides}(V,x,\delta)\), but
\[
i.1\notin(A.\mathrm{spend}(U,Q,V,x)).\mathrm{dome}
                                      (S.\mathrm{patch}.J+8).
\]
Because \(i.1\in A.\mathrm{dome}(2\operatorname{radiusB}(x))\),
any point within separation \(S.\mathrm{patch}.J+8\), or within
separation \(2\), remains inside
\(A.\mathrm{dome}(5\operatorname{radiusB}(x))\).
The `Plot.list` clause therefore gives the actual usability of \(k\)
at \(i.1\), including all frame tags in the box of radius \(2\).

If \(\operatorname{mcharge}(S,i.1,p)>0\), its parent base is within
\(S.\mathrm{patch}.J+8\) of \(i.1\). If \(p\in A.\mathrm{costs}\)
and \(\operatorname{toll}(U,p)>T\), it is an actual spent cost and
its parent base belongs to the forbidden spent place. If
\(p\notin A.\mathrm{costs}\), the actual `Plot.consumes` bound gives
\[
\operatorname{toll}(U,p)
 \leq\operatorname{fiery}(G,x,S.\mathrm{patch}.L)/2\leq T.
\]
Therefore every positively charged fine face has toll at most \(T\).

The same dichotomy for an actual bond \(b\) whose base is within
separation \(1\) of \(i.1\) gives
\[
\operatorname{wire}(Q,V,b)\leq T.
\]
For listed bonds, a value greater than \(T\) would enter spent aisles;
for unlisted bonds, `Plot.drive` gives
\(\operatorname{wire}(Q,V,b)\leq2W\operatorname{fiery}\leq T\).
All four bonds in the literal fuel formula have such bases.
Consequently
\[
\operatorname{fuel}(Q,V,i.1,i.2)\leq4T.
\]

The source `port_le` counts every eligible cover face:
\[
\begin{aligned}
\operatorname{port}(S,i.1,U)
&\leq
 \#\operatorname{box}(\operatorname{macroR}(S.\mathrm{patch}))
           \#\operatorname{PlaqAxes}\,T\\
&=6(2(S.\mathrm{patch}.J+7)
              S.\mathrm{patch}.L.\mathrm{val}+1)^4T.
\end{aligned}
\]
Using qdc,
\[
\begin{aligned}
\operatorname{toll}(V,i)
&\leq4T+
 \frac{6C}{(S.\mathrm{patch}.L.\mathrm{val})^2}
 (2(S.\mathrm{patch}.J+7)S.\mathrm{patch}.L.\mathrm{val}+1)^4T\\
&=\operatorname{rate}
 (S.\mathrm{patch}.J,S.\mathrm{patch}.L,C)\,T\\
&\leq\delta,
\end{aligned}
\]
contradicting the strict tide condition. Thus
\[
\boxed{
i\in A.\mathrm{tides}(V,x,\delta)
\Longrightarrow
i.1\in
(A.\mathrm{spend}(U,S.\mathrm{prediction}(U,k),V,x)).
 \mathrm{dome}(S.\mathrm{patch}.J+8).}
\]
This uses the actual stored input and actual tags. [witnessed][e01]

## 5. E01: the final natural constant and all eight outputs

The local bindings in `E01.answer` are
\[
R=P.j+8,\qquad
N=\operatorname{volumePrice}(R)+\operatorname{volumePrice}(2)
       +R+(2R+1)^4.
\]
Expanding every numerical type factor,
\[
\boxed{
N=25(2P.j+17)^4+P.j+15008.}
\]
Although the public contract chooses \(N\) after \(\delta\), this
specific witness depends only on \(P.j\).

After fixing \(L,W>0\), the source intersects the following scale
tails:
\[
\begin{aligned}
\operatorname{radiusB}(x)&\geq5R,\\
\tfrac12\operatorname{fiery}(G,x,L)
 &\leq\operatorname{largeT}(G,x,L),\\
2W\operatorname{fiery}(G,x,L)
 &\leq\operatorname{largeT}(G,x,L),\\
\operatorname{rate}(P.j,L,C)\operatorname{largeT}(G,x,L)
 &\leq\delta.
\end{aligned}
\]
Here \(C\) is obtained from \(\operatorname{qdc}(G,P.\mathrm{bind},P.j)\)
before \(L\). The last tail follows from §4.1 and \(\delta>0\).
The radius tail follows from
\(\lceil(\log x)^2\rceil\longrightarrow+\infty\).

The live period condition now also gives the required injectivity:
\[
\begin{aligned}
2(S.\mathrm{patch}.J+7)
 &=2R-2\\
 &<100+500R\\
 &\leq100(1+\operatorname{radiusB}(x))
 \leq c.\mathrm{val}.
\end{aligned}
\]
Multiplication by the positive \(S.\mathrm{patch}.L.\mathrm{val}\)
gives
\[
2\operatorname{macroR}(S.\mathrm{patch})
 <c.\mathrm{val}\,S.\mathrm{patch}.L.\mathrm{val}
 =f.\mathrm{val}.
\]
Thus the one-placement multiplicity estimate is only used after its
period qualification has actually been paid.

The five `Payments` conclusions, with the actual coarse prediction
shown in full, are
\[
\begin{aligned}
A.\mathrm{tides}(V,x,\delta)
 &\subseteq
 A.\mathrm{hit}(U,S.\mathrm{prediction}(U,k),V,x),\\
\#A.\mathrm{flags}
 &\leq4\,\#A.\mathrm{tides}(V,x,\operatorname{temp}(x)),\\
\#A.\mathrm{tides}(V,x,\delta)
 &\leq N\,
 (A.\mathrm{spend}(U,S.\mathrm{prediction}(U,k),V,x)).\mathrm{shares},\\
\#A.\mathrm{outs}(x)
 &\leq N\,\operatorname{radiusB}(x)^4 A.\mathrm{shares},\\
\#A.\mathrm{hit}(U,S.\mathrm{prediction}(U,k),V,x)
 &\leq N\,\operatorname{radiusB}(x)^4
 (A.\mathrm{spend}(U,S.\mathrm{prediction}(U,k),V,x)).\mathrm{shares}.
\end{aligned}
\]
The three `MacroStore` conclusions are, for every fine field,
coarse site and fine face in their stated domains,
\[
\begin{aligned}
\operatorname{port}(S,x,U)
 &=\sum_{p:\operatorname{Cell}(f)}
      \operatorname{mcharge}(S,x,p)\operatorname{toll}(U,p),\\
\sum_{x:\operatorname{Site}(c)}\operatorname{mcharge}(S,x,p)&\leq N,\\
0<\operatorname{mcharge}(S,x,p)
 &\Longrightarrow
 \operatorname{separation}(x,S.\mathrm{ratio}.\mathrm{parent}(p.1))
 \leq N.
\end{aligned}
\]
The last display restores the original site binding \(x\).
The sharper bound \(P.j+8\) was proved before enlarging to \(N\).
No volume appears in \(N\) or in the chosen scale tail.
[Payments/MacroStore][energy] · [E01.answer][e01]

## 6. E03: physical kernels, full transport, and both counting directions

### 6.1 Carriers and the actual operator-valued terms

The source carriers are
\[
\begin{aligned}
\operatorname{Cell}(n)&=\operatorname{Site}(n)
                                \times\operatorname{PlaqAxes},\\
\operatorname{Twin}(n)&=\operatorname{Cell}(n)\times\operatorname{Bool},\\
\operatorname{Bond}(n)&=\operatorname{Site}(n)\times\operatorname{Axis},\\
\operatorname{Layers2}&=\operatorname{TypeFace}(2)
                                 \mathbin{\oplus}\operatorname{TypeFace}(2),\\
\operatorname{Gain}&=\operatorname{Layers2}
                                 \mathbin{\oplus}\operatorname{TypeFace}(3),\\
\operatorname{Pay}(G)&=G.\mathrm{Color}\to_{\mathbb R}^{\mathrm{continuous}}
                                                    G.\mathrm{Color}.
\end{aligned}
\]
\(\operatorname{TypeFace}(r)\) is the source finite type of
\(r\)-element subsets of the four axes. Thus
\[
\#\operatorname{TypeFace}(1)=4,\quad
\#\operatorname{TypeFace}(2)=6,\quad
\#\operatorname{TypeFace}(3)=4,\quad
\#\operatorname{Layers2}=12,\quad
\#\operatorname{Gain}=16.
\]
These are counts of complete carrier types, not an expansion of a
color-valued field. \(\operatorname{mesh}\) maps the two Bool branches
to the two \(\operatorname{Layers2}\) summands;
\(\operatorname{pole}\) maps a bond axis to its one-face type.
\(\operatorname{meshEquiv}\) and \(\operatorname{poleEquiv}\) are the
actual bijections used in the summation proof.
[Carriers and kernels][rows] · [Blade and face types][blade] ·
[Type identifications][initial] · [meshEquiv/poleEquiv][e03]

For the source \(U:\operatorname{Config}(G,n)\),
\(x:\operatorname{Site}(n)\), path \(w:\operatorname{Walk}\), and
real coefficient \(a\),
\[
\operatorname{rated}(U,x,w,a)
  =a\,G.\mathrm{adjoint}(\operatorname{travel}(U,x,w))
\]
as a complete real continuous linear map. Since the actual adjoint
action is isometric,
\[
\|G.\mathrm{adjoint}(\operatorname{travel}(U,x,w))\|_{\mathrm{op}}
 \leq1,\qquad
\boxed{\|\operatorname{rated}(U,x,w,a)\|_{\mathrm{op}}\leq|a|.}
\]
This holds for every group-valued field and for winding paths.
There is no small-field premise at this step.
[norm_rated_le][e03] · [Adjoint isometry][colors]

For a scalar row \(K:\operatorname{Row}(\alpha,\beta)\),
the source terms at \(p:\operatorname{Co}(n,\alpha)\),
\(q:\operatorname{Co}(n,\beta)\), \(i:\operatorname{Cover}\) are
\[
\operatorname{priced}(R,d,U,K,p,q,i)=
\begin{cases}
\operatorname{rated}
 \bigl(U,p.1,\operatorname{route}(0,i,1),K(p.2,q.2,i)\bigr),
 &d\,\operatorname{route}(0,i,1).\mathrm{length}\leq R,\
   q.1=p.1+\operatorname{wrap}(n,i),\\
0,&\text{otherwise},
\end{cases}
\]
and
\[
\operatorname{lane}(R,d,U,K,p,q)
 =\sum_{i:\operatorname{Cover}}'
                  \operatorname{priced}(R,d,U,K,p,q,i).
\]
The cut tests the literal route length, including a winding route;
it does not test just the endpoint distance. [priced and lane][rows]

For the source \(M:\operatorname{Towers}(S.\mathrm{patch}.L)\),
\(x:\operatorname{Co}(f,\operatorname{Layers2})\),
\(y:\operatorname{Co}(c,\operatorname{Layers2})\), the actual lifted term is
\[
\begin{aligned}
&\operatorname{casted}(S,M,R,V,x,y,i)\\
&=\operatorname{rated}\!\left(
 \operatorname{replica}(S.\mathrm{ratio},V),x.1,
 \operatorname{route}
  (\operatorname{lift}(S.\mathrm{ratio}.\mathrm{residue}(x.1)),
                   S.\mathrm{patch}.L.\mathrm{val}\,i,1),
 M.\mathrm{mf}((S.\mathrm{ratio}.\mathrm{residue}(x.1),x.2),y.2,i)
                     \right)
\end{aligned}
\]
when both
\[
\begin{gathered}
\operatorname{route}
  (\operatorname{lift}(S.\mathrm{ratio}.\mathrm{residue}(x.1)),
                   S.\mathrm{patch}.L.\mathrm{val}\,i,1).\mathrm{length}
       \leq R,\\
y.1=S.\mathrm{ratio}.\mathrm{parent}(x.1)+\operatorname{wrap}(c,i)
\end{gathered}
\]
hold; it equals zero otherwise.
All arguments are those of `casted`; multiplication of the cover
point by the positive integer denotes the source additive scalar action.
The physical operators are
\[
\begin{aligned}
T.\Phi(R,V)(x,y)
 &=\sum_i'\operatorname{casted}
           (S,T.R,R,V,\operatorname{mesh}(x),\operatorname{mesh}(y),i),\\
T.\Phi'(R,V)(x,y)
 &=\operatorname{lane}
    (R,S.\mathrm{patch}.L.\mathrm{val},V,T.R.\mathrm{mn},
                         \operatorname{pole}(x),\operatorname{mesh}(y)),\\
T.N(R,V)(x,y)
 &=\operatorname{lane}
    (R,S.\mathrm{patch}.L.\mathrm{val},V,T.R.o,
                                               x,\operatorname{mesh}(y)).
\end{aligned}
\]
The domains are respectively
\(\operatorname{Twin}(f)\times\operatorname{Twin}(c)\),
\(\operatorname{Bond}(c)\times\operatorname{Twin}(c)\), and
\(\operatorname{Co}(c,\operatorname{Gain})\times\operatorname{Twin}(c)\).
[casted/leap/kick/gk][rows]

### 6.2 Absolute sums before periodization

For the source \(\eta\geq0\), \(K.\mathrm{strip}(\eta,A)\) means
\[
\forall a:\alpha,\ b:\beta,\quad
\sum_i' e^{\eta\operatorname{size}(i)}|K(a,b,i)|\leq A
\]
with actual summability of each nonnegative series.
The source \(\operatorname{size}\) is the sum of the absolute integer
coordinates of a cover point. The `Width.unweighted` proof gives
\[
\sum_i'|K(a,b,i)|\leq A,\qquad
\operatorname{Summable}(i\mapsto|K(a,b,i)|).
\]
[SumBudget][activities] · [Width/unweighted][laurent] · [Row.strip][circulant]

The general source lemma `anchored_of_terms` has finite types
\(m,n,\alpha,\beta\), bijections
\[
e:m\simeq\operatorname{Co}(c,\alpha),
\qquad
d:n\simeq\operatorname{Co}(c,\beta),
\]
and operator-valued terms \(F(i,j,u)\) satisfying
\[
\|F(i,j,u)\|_{\mathrm{op}}
 \leq
 \begin{cases}
 |K((e(i)).2,(d(j)).2,u)|,
 &(d(j)).1=(e(i)).1+\operatorname{wrap}(c,u),\\
 0,&\text{otherwise}.
 \end{cases}
\]
Its original nonnegative \(\operatorname{cap}\) is this right-hand side.

The coefficient envelope first proves each
\(\sum_u'\|F(i,j,u)\|_{\mathrm{op}}\) converges. Only then does the
source exchange the finite site sum with the infinite cover sum.
For every fixed input \(i:m\),
\[
\begin{aligned}
\sum_{j:n}\left\|\sum_u'F(i,j,u)\right\|_{\mathrm{op}}
&\leq\sum_{b:\beta}\sum_{y:\operatorname{Site}(c)}
       \sum_u'\operatorname{cap}(e(i),(y,b),u)\\
&=\sum_{b:\beta}\sum_u'
       \sum_{y:\operatorname{Site}(c)}
                  \operatorname{cap}(e(i),(y,b),u)\\
&=\sum_{b:\beta}\sum_u'|K((e(i)).2,b,u)|\\
&\leq(\#\beta)A.
\end{aligned}
\]
For each fixed \(u,b\), there is exactly one destination site
\(y=(e(i)).1+\operatorname{wrap}(c,u)\), even when different cover
points have the same wrap. Each cover point retains its own term.

For every fixed output \(j:n\), similarly
\[
\begin{aligned}
\sum_{i:m}\left\|\sum_u'F(i,j,u)\right\|_{\mathrm{op}}
&\leq\sum_{a:\alpha}\sum_u'
          |K(a,(d(j)).2,u)|\\
&\leq(\#\alpha)A.
\end{aligned}
\]
The unique source site at fixed \(u,a\) is
\((d(j)).1-\operatorname{wrap}(c,u)\).
No site-volume factor has been suppressed: its cancellation follows
from this exact finite-site equality. [anchored_of_terms][e03]

### 6.3 Endpoint anchors and the actual residue count

For any literal walk,
\[
\operatorname{separation}(x,\operatorname{stop}(x,w))
   \leq w.\mathrm{length}.
\]
The source `sep_walk` proves the same estimate after a map whose
positive edge increments have separation at most \(1\). Negative
increments follow by reversing the same edge. For the actual parent
map, odd block length gives
\[
S.\mathrm{ratio}.\mathrm{parent}(x+\operatorname{step}(i))
 =
\begin{cases}
S.\mathrm{ratio}.\mathrm{parent}(x)+\operatorname{step}(i),
 &\text{at the literal positive block boundary},\\
S.\mathrm{ratio}.\mathrm{parent}(x),&\text{otherwise}.
\end{cases}
\]
Hence the parent map has the required one-edge bound, including
periodic seam crossings. [sep_walk/parent_step][e03] · [parents_hop][crossing]

The endpoint needed by the lifted kernel is exact:
\[
\begin{aligned}
&\operatorname{stop}\!\left(
x,\operatorname{route}
  (\operatorname{lift}(S.\mathrm{ratio}.\mathrm{residue}(x)),
                 S.\mathrm{patch}.L.\mathrm{val}\,i,1)\right)\\
&\qquad=
S.\mathrm{ratio}.\mathrm{embed}
       (S.\mathrm{ratio}.\mathrm{parent}(x)+\operatorname{wrap}(c,i)).
\end{aligned}
\]
The proof substitutes
\[
x=S.\mathrm{ratio}.\mathrm{embed}(S.\mathrm{ratio}.\mathrm{parent}(x))
       +\operatorname{wrap}
          (f,\operatorname{lift}(S.\mathrm{ratio}.\mathrm{residue}(x))),
\]
uses the actual route endpoint on the cover, and then
\[
\operatorname{wrap}(f,S.\mathrm{patch}.L.\mathrm{val}\,i)
 =S.\mathrm{ratio}.\mathrm{embed}(\operatorname{wrap}(c,i)).
\]
Consequently the kernel cut at
\(\lfloor\operatorname{radiusB}(x)/100000\rfloor\)
implies endpoint-anchor separation at most
\(\lfloor\operatorname{radiusB}(x)/50\rfloor\).
Here the \(x\) in \(\operatorname{radiusB}(x)\) is the scale variable,
separate from the preceding lemma's fine-site binding.
[casted_endpoint, lane_anchored, leap_anchored][e03]

For \(\Phi\), the input type after the exact `splitCo` bijection is
\[
\operatorname{Co}(L,\operatorname{Layers2}),
\qquad
\#\operatorname{Co}(L,\operatorname{Layers2})=12(L.\mathrm{val})^4.
\]
The `Deep` input gives the per-fixed-type cover bound
\(P.C/(L.\mathrm{val})^2\). Therefore the two complete physical
counting directions are
\[
\begin{aligned}
\sum_{y:\operatorname{Twin}(c)}
       \|T.\Phi(\operatorname{till}(x),V)(v,y)\|_{\mathrm{op}}
&\leq\frac{12P.C}{(L.\mathrm{val})^2},\\
\sum_{v:\operatorname{Twin}(f)}
       \|T.\Phi(\operatorname{till}(x),V)(v,y)\|_{\mathrm{op}}
&\leq12(L.\mathrm{val})^4
                         \frac{P.C}{(L.\mathrm{val})^2}\\
&=12P.C(L.\mathrm{val})^2.
\end{aligned}
\]
The source includes every fine residue. In the other two kernels,
\[
\begin{array}{c|cc}
\text{physical kernel}&\text{complete row bound}&\text{complete column bound}\\
\hline
T.\Phi'&12P.C&4P.C\\
T.N&12P.C&16P.C
\end{array}
\]
at the same \(\operatorname{till}(x),V\).
[leap_anchored and E03.answer][e03] · [splitCo][shuttle] · [site_card][site]

The exact `E03.answer` witness, with its source local \(A\), is
\[
\boxed{
A=\max\bigl(1,\max(12P.C,\max(4P.C,16P.C))\bigr)>0.}
\]
There is no positivity field for \(P.C\) in `Teller`, so this
literal maximum is retained without adding such an assumption.
For every real scale \(x\), the source obtains \(\operatorname{Allowance}(A,T,x,V)\):
\[
\begin{array}{c|cc|cc}
 &\text{row}&\text{column}&\text{input anchor}&\text{output anchor}\\
\hline
T.\Phi&A/(L.\mathrm{val})^2&A(L.\mathrm{val})^2
 &S.\mathrm{ratio}.\mathrm{parent}\circ\operatorname{tagged}
 &\operatorname{tagged}\\
T.\Phi'&A&A&\operatorname{Prod.fst}&\operatorname{tagged}\\
T.N&A&A&\operatorname{Prod.fst}&\operatorname{tagged}
\end{array}
\]
For every nonzero matrix entry, the separation of these displayed
anchors is at most \(\lfloor\operatorname{radiusB}(x)/50\rfloor\).
\(\operatorname{tagged}(p)=p.1.1\) is the source full-twin base.
This is the `Anchored.stencil` conclusion about endpoint incidence;
it is not by itself a theorem about every field read by a larger
operation. [Anchored/Allowance][energy] · [E03.answer][e03]

## 7. E04: the complete label series and its transpose budget

### 7.1 Path length and retained label multiplicity

In this section the source \(T:\operatorname{PathData}(G)\),
\(a:\operatorname{Stage}\), \(R,d:\mathbb N\), and
\(\Lambda:\mathbb R\) satisfy
\[
T.\mathrm{Bounds}
 (a.\mathrm{clip},a.\mathrm{width},a.\mathrm{paths},\Lambda).
\]
For a source \(\operatorname{Slot}\) \(s\),
\[
s.\mathrm{offset}=\operatorname{stop}(0,s.\mathrm{walk}),
\qquad
s.\mathrm{length}=s.\mathrm{walk}.\mathrm{length}+4,
\]
and its complete transported curvature is
\[
s.\mathrm{eval}(U)
 =G.\mathrm{adjoint}(\operatorname{travel}(U,0,s.\mathrm{walk}))
       \bigl(G.\mathrm{curvature}
              (\operatorname{faceValue}(U,(s.\mathrm{offset},s.\mathrm{plaq})))\bigr).
\]
The extra \(4\) is the actual square length. [Slot][pathactions]

The source row label is \(i:\mathbb N\), with
\(T.\mathrm{row}(p.2,i)\in\mathbb R\times\operatorname{Slot}\).
The original definitions are
\[
\begin{aligned}
\operatorname{landing}(s,x)
  &=(\operatorname{wrap}(n,s.\mathrm{offset})+x,s.\mathrm{plaq}),\\
\operatorname{rich}(T,\sigma,b,i)
  &=|(T.\mathrm{row}(b,i)).1|\,
       e^{\sigma(T.\mathrm{row}(b,i)).2.\mathrm{length}},\\
\operatorname{grain}(T,R,d,p,u,i)
  &=
 \begin{cases}
 |(T.\mathrm{row}(p.2,i)).1|,
 &d(T.\mathrm{row}(p.2,i)).2.\mathrm{length}\leq R,\
  \operatorname{landing}((T.\mathrm{row}(p.2,i)).2,p.1)=u,\\
 0,&\text{otherwise},
 \end{cases}\\
\operatorname{crunch}(T,R,d,p,u)
  &=\sum_{i:\mathbb N}'\operatorname{grain}(T,R,d,p,u,i).
\end{aligned}
\]
The row-label sum remains over all natural labels. Different labels
with equal torus landings still contribute separately.
[landing/rich/grain/crunch_eq][e04]

The `Bounds.rows` clause gives, for each \(b:\operatorname{PlaqAxes}\),
\[
\operatorname{Summable}
 (i\mapsto\operatorname{rich}(T,a.\mathrm{width},b,i)),
\qquad
\sum_i'\operatorname{rich}(T,a.\mathrm{width},b,i)
 \leq a.\mathrm{paths}.
\]
Since \(a.\mathrm{width}>0\),
\[
0\leq\operatorname{grain}(T,R,d,p,u,i)
 \leq\operatorname{rich}(T,a.\mathrm{width},p.2,i).
\]
This proves summability for each retained pair of full faces before
any rearrangement. [grain_summable][e04]

### 7.2 Exact row and transpose sums

For the source test \(z:\operatorname{Cell}(n)\to\mathbb R\),
\[
\begin{aligned}
\sum_u\operatorname{crunch}(T,R,d,p,u)z(u)
 =\sum_i'\sum_u
       \operatorname{grain}(T,R,d,p,u,i)z(u).
\end{aligned}
\]
The inner finite sum is exactly
\[
\begin{cases}
|(T.\mathrm{row}(p.2,i)).1|\,
 z(\operatorname{landing}((T.\mathrm{row}(p.2,i)).2,p.1)),
 &d(T.\mathrm{row}(p.2,i)).2.\mathrm{length}\leq R,\\
0,&\text{otherwise}.
\end{cases}
\]
If \(t\geq0\) and
\[
z(\operatorname{landing}(s,p.1))
 \leq e^{a.\mathrm{width}\,s.\mathrm{length}}t
 \quad\text{for every source Slot }s,
\]
then
\[
\boxed{
\sum_u\operatorname{crunch}(T,R,d,p,u)z(u)
 \leq a.\mathrm{paths}\,t.}
\]
Taking \(z(u)=1,t=1\) gives the complete row bound
\(\sum_u\operatorname{crunch}(T,R,d,p,u)\leq a.\mathrm{paths}\).
[grain_sum, priced_sum, priced_le][e04]

For the transpose sum, fix a destination face \(p\), a label \(i\),
and an incoming plaquette type \(b\).
There is at most one incoming base site satisfying
\[
\operatorname{wrap}(n,(T.\mathrm{row}(b,i)).2.\mathrm{offset})
       +x=p.1,
\]
namely the source proof's
\[
x=p.1-\operatorname{wrap}
         (n,(T.\mathrm{row}(b,i)).2.\mathrm{offset}).
\]
Therefore
\[
\sum_u\operatorname{grain}(T,R,d,u,p,i)
 \leq\sum_{b:\operatorname{PlaqAxes}}
                  \operatorname{rich}(T,a.\mathrm{width},b,i).
\]
After the summability justification,
\[
\begin{aligned}
\sum_u\operatorname{crunch}(T,R,d,u,p)
&\leq\sum_{b:\operatorname{PlaqAxes}}\sum_i'
                  \operatorname{rich}(T,a.\mathrm{width},b,i)\\
&\leq6a.\mathrm{paths}.
\end{aligned}
\]
The factor \(6\) is present. There is no additional period factor
and no removal of repeated labels. [back_grain_le/back_sum_le][e04]

### 7.3 Whole-field domination and the kept-selector bound

The source truncation is
\[
\operatorname{shorten}(T,R,d,U,p)
 =\sum_i'
 \begin{cases}
 (T.\mathrm{row}(p.2,i)).1\,
       (T.\mathrm{row}(p.2,i)).2.\mathrm{atSite}(U,p.1),
 &(T.\mathrm{row}(p.2,i)).2.\mathrm{length}\,d\leq R,\\
 0,&\text{otherwise}.
 \end{cases}
\]
The absolute series is supplied by `PathData.ell_dominated`.
For each retained term, adjoint isometry and the exact gauge-group
inequality
\[
\|G.\mathrm{curvature}(u)\|\leq G.\mathrm{chord}(u)
\]
give
\[
\begin{aligned}
&\|(T.\mathrm{row}(p.2,i)).1\,
       (T.\mathrm{row}(p.2,i)).2.\mathrm{atSite}(U,p.1)\|\\
&\quad\leq
 |(T.\mathrm{row}(p.2,i)).1|\,
 \operatorname{toll}\!
   \left(U,\operatorname{landing}
                   ((T.\mathrm{row}(p.2,i)).2,p.1)\right).
\end{aligned}
\]
Thus the complete vector-valued sum satisfies
\[
\boxed{
\|\operatorname{shorten}(T,R,d,U,p)\|
 \leq\sum_u\operatorname{crunch}(T,R,d,p,u)
                                  \operatorname{toll}(U,u).}
\]
The endpoint identity is `travel_at`; no color coordinate is selected.
[ell_dominated][pathactions] · [shorten_valued][e04] ·
[Curvature norm contract][curvature]

The exact source selector is
\[
\operatorname{kept}(a.\mathrm{clip},t,p.1,U)
\Longleftrightarrow
\forall u:\operatorname{Cell}(n),\
 \operatorname{toll}(U,u)
 \leq t\exp\!\left(
       \frac{\operatorname{separation}(p.1,u.1)}
                         {a.\mathrm{clip}.\mathrm{relaxation}}\right).
\]
It quantifies over all faces of the actual torus.
The source Stage assumption is
\[
12\leq a.\mathrm{clip}.\mathrm{relaxation}\,a.\mathrm{width}.
\]
For every Slot \(s\),
\[
\begin{aligned}
\operatorname{separation}
 (p.1,\operatorname{landing}(s,p.1).1)
 &\leq s.\mathrm{walk}.\mathrm{length}
 \leq s.\mathrm{length},\\
\frac{\operatorname{separation}
 (p.1,\operatorname{landing}(s,p.1).1)}
 {a.\mathrm{clip}.\mathrm{relaxation}}
 &\leq a.\mathrm{width}\,s.\mathrm{length}.
\end{aligned}
\]
Using the preceding priced-sum bound,
\[
\boxed{
t\geq0,\ \operatorname{kept}(a.\mathrm{clip},t,p.1,U)
 \Longrightarrow
 \|\operatorname{shorten}(T,R,d,U,p)\|
       \leq a.\mathrm{paths}\,t.}
\]
[Stage.slow_selector][history] · [kept][pathactions] · [shorten_small][e04]

## 8. E04: the exact scale room for both the cut and its failed selector

### 8.1 The coarse/fine threshold ratio

The source `slope_nonneg` proves
\(G.\mathrm{slopeConstant}\geq0\) for every `Gauge`, without
assuming simplicity. It uses the nonnegative quadratic form
\[
-\operatorname{tr}(G.\mathrm{ad}(u)\circ G.\mathrm{ad}(u))
 =G.\mathrm{minusKilling}(u,u)\geq0,
\]
and the source definition
\(G.\mathrm{slopeConstant}=11G.\mathrm{casimir}/(24\pi^2)\).
This is a whole-adjoint trace statement; the supplied nonnegativity
identity is not replaced by a field-component expansion.
Since \(L.\mathrm{val}\geq1\),
\[
G.\mathrm{slopeConstant}\log L.\mathrm{val}\geq0.
\]
[slope_nonneg/shift_nonneg][e04] · [minusKilling_sq][casimir] ·
[Source slope normalization][colors]

For the source fixed real \(a\geq0\), choose a tail with
\(x>0\), \(x\geq a\), and \(\log x\geq1\).
Then
\[
\sqrt{x+a}\leq2\sqrt{x},
\qquad
(\sqrt{x})^{-1}\leq2(\sqrt{x+a})^{-1},
\]
and the nonnegative logarithms give
\[
(\log(\log x))^2\leq(\log(\log(x+a)))^2.
\]
Multiplication yields
\[
\boxed{\operatorname{temp}(x)\leq2\operatorname{temp}(x+a).}
\]
With the source \(a=G.\mathrm{slopeConstant}\log L.\mathrm{val}\),
this is exactly
\[
\operatorname{temp}(x)\leq2\operatorname{fiery}(G,x,L).
\]
[eventually_temp_le][e04]

### 8.2 The integer room statement, with all constants

For every fixed real \(a\) and every \(r>0\),
`eventually_room` chooses a tail satisfying
\[
\log x\geq100r+100,\qquad
x\geq8,\qquad x\geq a,\qquad x>-a.
\]
It proves the two conclusions
\[
\begin{gathered}
\operatorname{till}(x)+1
  \leq\left\lfloor\operatorname{radiusB}(x)/50\right\rfloor,\\
\forall k:\mathbb N,\quad
\operatorname{temp}(x+a)e^{k/r}<2
 \Longrightarrow
 k+1\leq\left\lfloor\operatorname{radiusB}(x)/50\right\rfloor.
\end{gathered}
\]
The parameter \(a\) need not be nonnegative for this lemma.

Indeed
\[
(\log x)^2\leq\operatorname{radiusB}(x),\qquad
\operatorname{radiusB}(x)\geq100,
\]
and therefore
\[
\begin{aligned}
\left\lfloor\frac{\operatorname{radiusB}(x)}{100000}\right\rfloor+1
&\leq
 \left\lfloor\frac{\operatorname{radiusB}(x)}{100}\right\rfloor+1\\
&\leq
 2\left\lfloor\frac{\operatorname{radiusB}(x)}{100}\right\rfloor\\
&\leq\left\lfloor\frac{\operatorname{radiusB}(x)}{50}\right\rfloor.
\end{aligned}
\]
For the second conclusion, \(x+a>0\) and \(x\geq a,x\geq8\) give
\[
2\sqrt{x+a}\leq x.
\]
Since \(\exp((\log(\log(x+a)))^2)\geq1\),
\[
(\sqrt{x+a})^{-1}\leq\operatorname{temp}(x+a).
\]
The assumed strict inequality implies
\[
e^{k/r}<2\sqrt{x+a}\leq x,
\qquad k<r\log x.
\]
The fixed logarithmic margin pays the extra integer unit:
\[
\begin{aligned}
(\log x)^2-50r\log x-50
 &=\log x(\log x-50r)-50\\
 &\geq100(50r+100)-50\\
 &=5000r+9950>0.
\end{aligned}
\]
Hence
\[
50(k+1)<50r\log x+50
     <(\log x)^2\leq\operatorname{radiusB}(x),
\]
which implies the stated natural-division bound.
The displayed arithmetic expands the source's exact inequalities;
it does not change its constants. [eventually_room][e04]

### 8.3 The parent-distance allowance

For the source ratio \(q:\operatorname{Ratio}(m,n)\),
\[
q.\mathrm{count}.\mathrm{val}\,
  \operatorname{separation}(q.\mathrm{parent}(b),q.\mathrm{parent}(e))
 \leq \operatorname{separation}(b,e)+q.\mathrm{count}.\mathrm{val}.
\]
Because \(q.\mathrm{count}.\mathrm{val}\geq1\),
\[
\boxed{
\operatorname{separation}(q.\mathrm{parent}(b),q.\mathrm{parent}(e))
 \leq \operatorname{separation}(b,e)+1.}
\]
This coarser bound is exactly the one used in `E04.lanes`.
The source did not substitute an unqualified exact factor
\(1/q.\mathrm{count}.\mathrm{val}\).
[parent_separation][e04] · [foreshorten][spend]

## 9. E04: all seven lane clauses and both branches of the cutoff field

### 9.1 The common pre-blocking price

For the source Stage \(a\),
\[
\boxed{
\operatorname{capacity}(a)
 =7a.\mathrm{paths}+\sqrt{a.\mathrm{clip}.\mathrm{direct}}>0.}
\]
The exact three inequalities are
\[
a.\mathrm{paths}\leq\operatorname{capacity}(a),\qquad
6a.\mathrm{paths}\leq\operatorname{capacity}(a),\qquad
\sqrt{a.\mathrm{clip}.\mathrm{direct}}
        \leq\operatorname{capacity}(a).
\]
The first two terms come from different row and column counts.
The last covers the direct-curvature branch.
[capacity/capacity_ge/capacity_pos][e04]

The source `lanes` takes
\[
\begin{gathered}
T.\mathrm{Bounds}
 (a.\mathrm{clip},a.\mathrm{width},a.\mathrm{paths},\Lambda),\\
\operatorname{capacity}(a)\leq A,\qquad t\geq0,\qquad d>0,\\
q:\operatorname{Site}(n)\to\operatorname{Site}(m),\\
\forall b,e,\quad
 \operatorname{separation}(q(b),q(e))
       \leq\operatorname{separation}(b,e)+1,
\end{gathered}
\]
and precisely the two room conclusions of §8.2, with
\(t\) and \(a.\mathrm{clip}.\mathrm{relaxation}\).
It supplies \(\operatorname{LaneCounts}(T,x,t,a.\mathrm{clip},A,d,q)\).

The seven complete clauses are:

1. For every \(p,u:\operatorname{Cell}(n)\),
   \[
   0\leq\operatorname{crunch}(T,\operatorname{till}(x),d,p,u).
   \]
2. For every \(p\),
   \[
   \sum_u\operatorname{crunch}(T,\operatorname{till}(x),d,p,u)\leq A.
   \]
3. For every \(p\),
   \[
   \sum_u\operatorname{crunch}(T,\operatorname{till}(x),d,u,p)\leq A.
   \]
4. Positive \(\operatorname{crunch}\) implies
   \[
   \operatorname{separation}(q(p.1),q(u.1))
     \leq\left\lfloor\operatorname{radiusB}(x)/50\right\rfloor.
   \]
5. For every complete field \(U:\operatorname{Config}(G,n)\),
   \[
   \|\operatorname{shorten}(T,\operatorname{till}(x),d,U,p)\|
      \leq\sum_u\operatorname{crunch}(T,\operatorname{till}(x),d,p,u)
                      \operatorname{toll}(U,u).
   \]
6. For every complete field \(V\),
   \[
   \operatorname{kept}(a.\mathrm{clip},t,p.1,V)
    \Longrightarrow
    \|\operatorname{shorten}(T,\operatorname{till}(x),d,V,p)\|\leq At.
   \]
7. For every \(V:\operatorname{Config}(G,n)\),
   \(i:\operatorname{Site}(n)\), and \(j:\operatorname{Cell}(n)\),
   \[
   t\exp\!\left(
       \frac{\operatorname{separation}(i,j.1)}
                 {a.\mathrm{clip}.\mathrm{relaxation}}\right)
          <\operatorname{toll}(V,j)
   \Longrightarrow
   \operatorname{separation}(q(i),q(j.1))
       \leq\left\lfloor\operatorname{radiusB}(x)/50\right\rfloor.
   \]

For clause 4, a positive sum yields an actual label \(i\) with
\[
d(T.\mathrm{row}(p.2,i)).2.\mathrm{length}
          \leq\operatorname{till}(x)
\]
and the prescribed landing. Since \(d\geq1\),
\[
\operatorname{separation}(q(p.1),q(u.1))
 \leq (T.\mathrm{row}(p.2,i)).2.\mathrm{length}+1
 \leq\operatorname{till}(x)+1.
\]
For clause 7, the exact global group bound is
\(\operatorname{toll}(V,j)\leq2\).
The violating-selector inequality is therefore strictly below \(2\);
the second room statement applies to the actual integer separation.
The selector itself remains global. The conclusion confines each of
its possible violating witnesses.
[LaneCounts][energy] · [grain_reached and lanes][e04] · [chord_le_two][matrixgroup]

### 9.2 Both full-color branches of `thinned`

The source \(p:\operatorname{Twin}(n)\) has two branches.
If \(p.2=\mathrm{true}\), \(\operatorname{thinned}\) is
\(\operatorname{shorten}\) when the actual kept predicate holds,
and zero otherwise. Clause 6 gives the norm bound \(At\) in both
cases.

If \(p.2=\mathrm{false}\), the source value is
\[
\left(
 \begin{cases}
 1,&\operatorname{toll}(V,p.1)=0,\\
 \min(1,t/\operatorname{toll}(V,p.1)),
       &\operatorname{toll}(V,p.1)\ne0
 \end{cases}\right)
 \sqrt{a.\mathrm{clip}.\mathrm{direct}}\,
 G.\mathrm{curvature}(\operatorname{faceValue}(V,p.1)).
\]
When the toll is zero, the curvature-norm bound makes the whole
curvature vector zero. Otherwise the toll is positive, and
\[
\begin{aligned}
\|\operatorname{thinned}
 (T,a.\mathrm{clip},t,d,\operatorname{till}(x),V,p)\|
&\leq
 \min(1,t/\operatorname{toll}(V,p.1))\,
       A\,\operatorname{toll}(V,p.1)\\
&\leq\frac{t}{\operatorname{toll}(V,p.1)}
       A\,\operatorname{toll}(V,p.1)\\
&=At.
\end{aligned}
\]
The assumptions are \(t\geq0\),
\(\sqrt{a.\mathrm{clip}.\mathrm{direct}}\leq A\), and the same
\(\operatorname{LaneCounts}\) receipt. Thus
\[
\boxed{
\forall p:\operatorname{Twin}(n),\quad
\|\operatorname{thinned}
 (T,a.\mathrm{clip},t,d,\operatorname{till}(x),V,p)\|\leq At.}
\]
This is a whole-\(G.\mathrm{Color}\) estimate on each full Twin
argument. [thinned][rows] · [thinned_le][e04]

## 10. E04: the actual `vision`, `Mv`, and `Mw` maxima

The source `zip` is the finite complete operator action
\[
\operatorname{zip}(g,a,p)=\sum_b g(p,b)(a(b)),
\]
where \(g\) takes values in \(\operatorname{Pay}(G)\).
For \(D\geq0\), \(\|a(b)\|\leq D\), and
\(\sum_b\|g(p,b)\|_{\mathrm{op}}\leq C\),
\[
\begin{aligned}
\|\operatorname{zip}(g,a,p)\|
&\leq\sum_b\|g(p,b)(a(b))\|\\
&\leq\sum_b\|g(p,b)\|_{\mathrm{op}}\|a(b)\|\\
&\leq D\sum_b\|g(p,b)\|_{\mathrm{op}}
 \leq CD.
\end{aligned}
\]
No color-dimension or site count is inserted: the hypothesis is the
already complete physical row sum. [zip_le][e04]

Return to \(T:\operatorname{Tube}(G,S)\). The original definitions are
\[
\begin{aligned}
T.\mathrm{vision}(R,s,V)
 &=\operatorname{thinned}
     (T.\mathrm{down},T.\mathrm{low},s,S.\mathrm{patch}.L.\mathrm{val},R,V),\\
T.\mathrm{Mv}(R,s,V)
 &=\operatorname{zip}(T.\Phi(R,V),T.\mathrm{vision}(R,s,V)),\\
T.\mathrm{Mw}(R,s,V)
 &=\operatorname{zip}(T.\Phi'(R,V),T.\mathrm{vision}(R,s,V)).
\end{aligned}
\]
In `max_paid`, \(A,C:\mathbb R\) satisfy
\[
C\geq0,\qquad \sqrt{T.\mathrm{low}.\mathrm{direct}}\leq A,
\]
and the inputs are the actual
\[
\begin{gathered}
\operatorname{Allowance}(C,T,x,V),\\
\operatorname{LaneCounts}
 (T.\mathrm{down},x,\operatorname{temp}(x),T.\mathrm{low},
            A,S.\mathrm{patch}.L.\mathrm{val},\mathrm{id}),\\
\operatorname{temp}(x)\leq
                  2\operatorname{fiery}(G,x,S.\mathrm{patch}.L).
\end{gathered}
\]
The source local \(t=\operatorname{fiery}(G,x,S.\mathrm{patch}.L)\)
then gives
\[
\|T.\mathrm{vision}(\operatorname{till}(x),\operatorname{temp}(x),V)(b)\|
 \leq A\operatorname{temp}(x)\leq2At
 \quad(b:\operatorname{Twin}(c)).
\]
The complete physical rows of §6 yield
\[
\begin{aligned}
\|T.\mathrm{Mv}(\operatorname{till}(x),\operatorname{temp}(x),V)(b)\|
 &\leq\frac{C}{(S.\mathrm{patch}.L.\mathrm{val})^2}\,2At
 \quad(b:\operatorname{Twin}(f)),\\
\|T.\mathrm{Mw}(\operatorname{till}(x),\operatorname{temp}(x),V)(b)\|
 &\leq2ACt
 \quad(b:\operatorname{Bond}(c)).
\end{aligned}
\]
Because \(A\geq0,C\geq0\),
\[
2A\leq2A(1+C),\qquad 2AC\leq2A(1+C).
\]
Therefore
\[
\boxed{\operatorname{Maximum}(2A(1+C),T,x,V)}
\]
with the three exact bounds
\[
\begin{aligned}
\|T.\mathrm{vision}(\operatorname{till}(x),\operatorname{temp}(x),V)(b)\|
 &\leq2A(1+C)\operatorname{fiery}(G,x,S.\mathrm{patch}.L),\\
\|T.\mathrm{Mv}(\operatorname{till}(x),\operatorname{temp}(x),V)(b)\|
 &\leq\frac{2A(1+C)}{(S.\mathrm{patch}.L.\mathrm{val})^2}
                \operatorname{fiery}(G,x,S.\mathrm{patch}.L),\\
\|T.\mathrm{Mw}(\operatorname{till}(x),\operatorname{temp}(x),V)(b)\|
 &\leq2A(1+C)\operatorname{fiery}(G,x,S.\mathrm{patch}.L).
\end{aligned}
\]
The respective domains of \(b\) are exactly those in the preceding
display. [Maximum][energy] · [max_paid][e04]

Finally `E04.answer` takes an arbitrary supplied \(\mathrm{E03}\)
witness \(C>0\) and binds
\[
A=\operatorname{capacity}(P.\mathrm{top})
       +\operatorname{capacity}(P.\mathrm{below}).
\]
Its common output price is thus exactly
\[
\boxed{
2\left(
 7P.\mathrm{top}.\mathrm{paths}
  +\sqrt{P.\mathrm{top}.\mathrm{clip}.\mathrm{direct}}
  +7P.\mathrm{below}.\mathrm{paths}
  +\sqrt{P.\mathrm{below}.\mathrm{clip}.\mathrm{direct}}
 \right)(1+C).}
\]
For the actual supplied `Work.E03.answer`,
\[
C=\max(1,\max(12P.C,\max(4P.C,16P.C))).
\]
Here \(C\) is the E03 output constant, while \(P.C\) is the original
Teller tower price; they are not silently identified.

After fixing \(L,W\), the source intersects the supplied E03 scale
tail with the following three tails:

- `eventually_temp_le` at
  \(a=G.\mathrm{slopeConstant}\log L.\mathrm{val}\);
- `eventually_room` at that same \(a\) and
  \(r=P.\mathrm{top}.\mathrm{clip}.\mathrm{relaxation}\);
- `eventually_room` at \(a=0\) and
  \(r=P.\mathrm{below}.\mathrm{clip}.\mathrm{relaxation}\).

The two actual lanes are
\[
\begin{aligned}
&\operatorname{LaneCounts}
 (T.\mathrm{up},x,\operatorname{fiery}(G,x,L),T.\mathrm{high},
                  2A(1+C),1,S.\mathrm{ratio}.\mathrm{parent}),\\
&\operatorname{LaneCounts}
 (T.\mathrm{down},x,\operatorname{temp}(x),T.\mathrm{low},
                  2A(1+C),L.\mathrm{val},\mathrm{id}).
\end{aligned}
\]
For the maximum proof the lower lane is first obtained with the
smaller constant \(A\); the final common constant is used only after
\(A\leq2A(1+C)\). The upper and lower path cut lengths remain \(1\)
and \(L.\mathrm{val}\), respectively. This preserves the fine-unit
cutoff convention. [E04.answer][e04]

## 11. Where these exact outputs enter the actual construction

### 11.1 The unhit nonlinear defect uses both complete bounds

In `Next.Fluctuations.bare`, the source calls E01 with \(\delta=1\)
and obtains its complete `outs` count. It takes
\(\operatorname{Maximum.up}\) from the same E04 call at the same
\(S,T,F,A,U,k,V,x\). The local bindings in `Bare.lower_cost` are
\(A,C,t,h,e\), with the exact loss
\[
\operatorname{loss}(A,C,t,h,e)
 =2(At)(Che)+(At)(C(At)e).
\]
The factor \(2\) counts the two complete Bool branches in
\(\mathrm{workL}\). In \(\mathrm{workD}\), the two branches and the
literal quadratic factor \(1/2\) give the displayed single second
term.

For the original local \(s=Y.\mathrm{outs}(x)
 \setminus Y.\mathrm{hit}(U,S.\mathrm{prediction}(U,k),V,x)\),
E01 supplies
\[
\#s\leq N\operatorname{radiusB}(x)^4Y.\mathrm{shares}.
\]
The separate nonlinear estimate supplies each whole-field defect
bound. The scale supplier then proves
\[
N\operatorname{radiusB}(x)^4
     \operatorname{loss}(A,C,t,h,e)\leq\varepsilon t^2,
\]
so the finite sum obeys
\[
\begin{aligned}
&\sum_{i\in s}
 \bigl(T.\mathrm{workL}(\operatorname{till}(x),U,
      S.\mathrm{prediction}(U,k),V,\operatorname{temp}(x),i)
       +T.\mathrm{workD}(\operatorname{till}(x),V,
                               \operatorname{temp}(x),i)\bigr)\\
&\qquad\geq-\varepsilon t^2Y.\mathrm{shares}.
\end{aligned}
\]
The E01/E04 constants are independent of the current torus; the
separate scale tail may depend on \(P,L,W,\varepsilon\).
[Actual bare proof][bare] ·
[Local nonlinear derivation](local_nonlinear_defect_derivation.md)

### 11.2 The affected and positive-energy uses retain the transpose costs

The direct consumer bodies give the following exact placements.

| Source consumer | Actual E01/E03/E04 input used | Scope retained |
|---|---|---|
| `E06.dropped_cost` | `LaneCounts.dropped` locates each failed-selector witness in the local paid region | Actual \(U\), actual fine face and source threshold \(\operatorname{fiery}\) |
| `E06.dropped_bill` | `attic,finite,back,maps,valued` exchange the finite paid-face sums and price all labels | Complete column budget and actual \(A.\mathrm{swell}(U,\operatorname{fiery})\) |
| `E06.answer` | `Maximum.phi` for both fine direct and path contributions; `Maximum.hot` for noise | Blocking floor first, then sufficiently large \(W\), then the scale tail |
| `E07.price_at` | Both lanes, all E03 kernels, Maximum, MacroStore and Payments | Fine excess uses the threshold \(\operatorname{fiery}\); noise excess uses every actual aisle |
| `E07.answer` | `Payments.covers` | Hit-face cost is paid by \(\operatorname{radiusB}^4(A.\mathrm{spend}).\mathrm{shares}\), with its higher \(\operatorname{largeT}\) cutoff |
| `E09.assemble` | `Payments.flags,fee,ours` and its actual source sets | Combines the finite flags, outside-face error and spent-input payments |
| `Integrated.pressure_grants` | `Bid.issues` with the actual E01–E09 answers | The separately supplied `EBare` premise remains explicit |

For example, the \(\Phi\) term in `E07.price_at` uses its complete
column cost \(a(L.\mathrm{val})^2\), where \(a\) is that consumer's
E03 constant. The local small-field cost carries this positive
\(L^2\) factor. Its pre-blocking excess payment uses the separately
derived weighted transfer bound. Replacing the column estimate by
the row estimate \(a/(L.\mathrm{val})^2\) would change the argument.

In `E07.answer`, the source local
\(Z=\operatorname{seatBill}
 (P.\mathrm{top}.\mathrm{clip},P.\mathrm{below}.\mathrm{clip},
  P.\mathrm{bind},a,d,D,W,P.j,L)\geq0\)
is selected after \(L,W\). Its exact final price enlargement is
\[
\begin{aligned}
Z\,t^2\#A.\mathrm{hit}(U,Q,V,x)
 &\leq ZN\,t^2\operatorname{radiusB}(x)^4
                    (A.\mathrm{spend}(U,Q,V,x)).\mathrm{shares}\\
 &\leq(ZN+1)t^2\operatorname{radiusB}(x)^4
                    (A.\mathrm{spend}(U,Q,V,x)).\mathrm{shares}.
\end{aligned}
\]
Here \(Q=S.\mathrm{prediction}(U,k)\) and
\(t=\operatorname{fiery}(G,x,L)\) are the original bindings of
that consumer. The definitions and internal suppliers of
`seatBill,preBill,macroLarge,macroSmall,dCost` are not expanded
by this unit. This paragraph checks the precise use of the E01
count, rather than certifying the entire E07 energy estimate.
[Selected E06 bodies][e06] · [Complete direct E07 body][e07] ·
[E09 assembly][e09] · [Integrated placement][integrated]

## 12. Uniformity and the remaining analytic boundary

| Conclusion | Constant or threshold may depend on | Uniform over, after the stated hypotheses |
|---|---|---|
| E01 chosen \(N\) | Only \(P.j\) for the actual displayed witness | \(G,\delta,L,W,x,c,f,S,T,F,A,U,k,V\) at the valid scale/period tail |
| E01 qdc price | \(G,P.\mathrm{bind},P.j\) | Blocking side, live periods, actual usable tags and complete fields |
| E01 scale tail | Fixed \(G,P,\delta,L,W\) and the chosen qdc receipt | Live periods and all live data |
| E03 chosen \(A\) | \(P.C\) and the fixed carrier-type counts | Every real scale, all periods and fields satisfying Funds |
| E04 capacity | The Stage path price and direct clip coefficient | Every path label and full field on the actual torus |
| E04 common price | \(P.\mathrm{top},P.\mathrm{below}\) and the supplied E03 price | \(L,W\), then all sufficiently large scales and live data |
| E04 scale room | The fixed logarithmic shift and both relaxation constants; any scale tail in the supplied E03 | Live periods, fields, tags, stores and forests |
| Anchored stencil | The actual finite route cut | The displayed endpoint anchors |
| Lane dropped clause | The same \(x,t\) and exact relaxation | Every violating witness of the global selector |

The direct proofs expanded here establish the complete records at
their actual contracts. They do not independently produce the
following inputs:

1. The path `Bounds` of `Funds.feeds`, including its exponential
   full-path-length budget. E04 uses the row part of this existing
   receipt; existence of all history rows is a separate analytic
   construction.
2. The physical `Towers.Deep` prices of `Funds.crosses`, in
   particular the per-fixed-residue \(L^{-2}\) cover estimate for
   `mf`. E03 proves the exact passage from that cover estimate to
   the whole physical field, including its \(L^2\) column cost.
3. The nonlinear synchronization and nearest-point analytic
   suppliers behind `Pressure.planting` and `qdc`. Their actual
   gauge and predictor algebra was expanded in the unhit-gauge
   unit; the residual analytic estimate remains separate.
4. The gauge-group curvature norm and adjoint isometry contracts.
   This unit uses them on whole vectors and operators. Their
   existence is not inferred merely from the counting argument.
5. The remaining E05/E06/E07/E09 analytic estimates and the
   nonlinear `EBare` supplier. The selected consumer checks above
   do not reproduce all of their imported dependencies.

In particular, this work does not claim a simultaneous global gauge
choice, a derivative estimate across tag changes, a new mass-gap
result, or completion of the transitive YM proof. It supplies the
explicit E01/E03/E04 calculations and their exact use at the
previously identified boundary.

## 13. Verification scope

The companion
`gauge_analytic_producers_source_registry.json` records the pinned
whole-file hashes, literal declaration tokens, source lines,
inspection status and selected supplying references.
Its companion
`gauge_analytic_producers_registry_check.json` checks those records
against the committee checkout and the original archive.
The checker verifies exact file/token consistency and the registered
references; it does not run Lean, establish mathematical truth, or
authenticate Git history.

The author receipt passes 40 whole-file checks, 358 exact declarations,
40 original-archive comparisons, and 144 selected reference checks.
The inspection counts are 207 definitions/contracts, 150 statements with
direct proof bodies read, and one explicitly imported contract.

Complete direct source files read for this unit include
`Work/E01.lean`, `Work/E03.lean`, `Work/E04.lean`,
`Bid/Energy.lean`, `Pressure/Seeds.lean`, `Pressure/Rows.lean`,
and `Next/FLUCTUATIONS/Bare.lean`.
The registry separately records targeted definitions, geometry
proofs, summability proofs, the selected E06/E09 bodies, and the
direct E07 body. No full reinspection of every transitive import is
claimed.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[energy]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Bid/Energy.lean
[seeds]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Seeds.lean
[stacks]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/PREC/Stacks.lean
[support]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Support.lean
[site]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Site.lean
[rows]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Rows.lean
[cost]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Pressure/Cost.lean
[e01]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E01.lean
[spend]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Corona/Spend.lean
[fill]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Corona/Fill.lean
[faces]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Faces.lean
[treasury]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Vac/Treasury.lean
[blade]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Exterior/Blade.lean
[initial]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Exterior/Initial.lean
[e03]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E03.lean
[colors]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean
[activities]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Activities.lean
[laurent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Laurent/Eval.lean
[circulant]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Circulant.lean
[crossing]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Crossing.lean
[shuttle]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Shuttle.lean
[pathactions]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/PathActions.lean
[e04]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E04.lean
[curvature]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Curvature.lean
[history]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean
[casimir]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Casimir.lean
[matrixgroup]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean
[bare]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FLUCTUATIONS/Bare.lean
[e06]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E06.lean
[e07]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E07.lean
[e09]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Work/E09.lean
[integrated]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Integrated.lean

[block]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean
[patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean
