# A full positive reference with a rough diagonal compensation

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, source agent.
Construction suggested by the coordinating agent; derivation and
coefficient estimates below by the source agent. Parent: Issue72.
Input: 8316bf4e302d1e3c734f433907e174c983628666.
Independent AI review is required. No criterion change is claimed.

A positive full auxiliary Pfaffian can replace the good-region
Pfaffian with a coefficient cost depending only on rough volume.
The opposite quadratic remains exactly in the rough interaction.
This establishes a deterministic reference comparison, not a
probability estimate for its scalar measure or a physical signed
normalizer.

## 1. Actual full matrix and a rough-only diagonal

Use the exact \(G,D,\mathcal A,c,H,\rho,\beta\) of
[collared_good_compression.md](collared_good_compression.md), with
the additive running-mass caveat stated there. On its complete complex
neighborhood,
\[
 \operatorname{Re}\mathcal A_G\ge cI,\qquad
 \|\mathcal A\|\le H,\qquad
 c=[27\pi^2L(L-1)]^{-1},\qquad 0<c<1.
\tag{1}
\]
The matrix \(\mathcal A\) acts on every original fine Majorana
coordinate. Neither its rough block nor its full physical Pfaffian
is assumed nonsingular.

Set the positive number
\[
 \mu=H+\frac{2H^2}{c}+c .
\tag{2}
\]
Add \(\mu\) to all twelve diagonal coordinates at every site in \(D\):
\[
 \mathcal A_+
 =\begin{pmatrix}
   \mathcal A_G&\mathcal A_{GD}\\
   \mathcal A_{DG}&\mathcal A_{DD}+\mu I
  \end{pmatrix}.
\tag{3}
\]
Every coordinate in both regions remains. The complete spinor and
adjoint color identity is used in the added diagonal.

For arbitrary complete vectors \(u\) on \(G\) and \(v\) on \(D\),
\[
\begin{split}
 \operatorname{Re}\langle(u,v),\mathcal A_+(u,v)\rangle
 &\ge c\|u\|^2-2H\|u\|\|v\|+(\mu-H)\|v\|^2\\
 &\ge\frac c2\|u\|^2+
       \left(\mu-H-\frac{2H^2}{c}\right)\|v\|^2\\
 &=\frac c2\|u\|^2+c\|v\|^2 .
\end{split}
\tag{4}
\]
Thus the actual full auxiliary matrix has
\[
 \boxed{\operatorname{Re}\mathcal A_+\ge(c/2)I,\qquad
                      \|\mathcal A_+^{-1}\|\le2/c.}
\tag{5}
\]
The proof uses only the good gap and full operator bound (1).
It is valid for arbitrary compact rough fields and for the entire
complex neighborhood already admitted in (1).

The added diagonal preserves charge-compatible skewness, the
original real adjoint structure and gamma-five Hermiticity at real
physical inputs. The full accretive homotopy from the identity
therefore fixes the auxiliary oriented Pfaffian as positive.
All singular physical fibers remain in the exact compensation below.

## 2. The local Pfaffian ratio without an exterior-volume loss

Let \(N_D\) be the rough fine-site count, so the rough block has
\(12N_D\) coordinates. Its full Schur matrix in (3) is
\[
 \mathcal A_{D,+}
 =\mathcal A_{DD}+\mu I
           -\mathcal A_{DG}\mathcal A_G^{-1}\mathcal A_{GD}.
\tag{6}
\]
Set \(u=-\mathcal A_G^{-1}\mathcal A_{GD}v\). Then
\(\mathcal A_+(u,v)=(0,\mathcal A_{D,+}v)\).
Equation (4), without a normality assumption, yields
\[
 \operatorname{Re}\langle v,\mathcal A_{D,+}v\rangle
 \ge(c/2)\|u\|^2+c\|v\|^2
 \ge c\|v\|^2 .
\tag{7}
\]
This is slightly stronger than the \(c/2\) bound sufficient for
the proposed comparison.

Write the charge-normalized Pfaffians as
\[
 p_G=\frac{\operatorname{Pf}(C_G\mathcal A_G)}
                         {\operatorname{Pf}C_G},\qquad
 p_+=\frac{\operatorname{Pf}(C\mathcal A_+)}
                         {\operatorname{Pf}C}.
\tag{8}
\]
Complete-site ordering has even regional sizes, so the exact block
Pfaffian identity is
\[
 \frac{p_+}{p_G}
  =\frac{\operatorname{Pf}(C_D\mathcal A_{D,+})}
                         {\operatorname{Pf}C_D}.
\tag{9}
\]
It also holds on the complex domain. The singular values of
\(\mathcal A_{D,+}\) are at least \(c\) by (7).
The charge matrix is unitary, and singular values of its skew
product occur in complete pairs. Therefore
\[
 \boxed{\left|\frac{p_G}{p_+}\right|
                 \le c^{-6N_D}\le(2/c)^{6N_D}.}
\tag{10}
\]
At real physical inputs the ratio is positive. Both factors in
(8) have their positive accretive orientation; (9) fixes the
orientation of its Schur factor. This is a cost per rough site,
with no factor depending on the volume of \(G\).

No physical rough Pfaffian was divided out. Equation (10)
concerns the nonvanishing auxiliary Schur matrix (6).

## 3. Complete coefficient and rooted cost of the ratio

The pointwise inequality (10) is not itself a Taylor/support bound.
For that stronger statement use the complete interpolation
\[
 \mathcal A_t=(1-t)
       \begin{pmatrix}\mathcal A_G&0\\0&I_D\end{pmatrix}
                         +t\mathcal A_+,\qquad 0\le t\le1.
\tag{11}
\]
Every coordinate remains in both endpoints. Equations (1), (5),
and \(c<1\) give
\[
 \operatorname{Re}\mathcal A_t\ge(c/2)I,\qquad
 H_+=H+\mu+1
\tag{12}
\]
as a sufficient common complete length-weighted block row and
column bound. Original path coefficients are multiplied only by
numbers in \([0,1]\); the new term is on site. All long paths,
aliases, winding terms and intermediate-level variables stay.

Apply the explicit coefficientwise-supremum construction (18)--(27)
of the good-compression note with the substitutions
\[
 c\longmapsto c/2,\qquad H\longmapsto H_+,
\tag{13}
\]
and the same \(\rho,\beta,L,k\). This is an explicit prescription:
choose its least allowed \(\ell,N\), then its specified \(V_N\),
positive coefficient radius and support exponent.
Intersect those latter two values with the previously admitted
ones; call the resulting radius and exponent \(s_+,a_+\).
Let \(\Lambda_{+,{\rm row}}\) and \(\Lambda_{+,{\rm root}}\)
be exactly the two expressions (27) evaluated with (13).
They bound the entire \(\mathcal A_t^{-1}\), uniformly in \(t\),
volume, starting free depth, and the fixed cut geometry.

Use the same fixed-geometry convention as that theorem: every
analytic coefficient keeps its full gauge-word support. Membership
labels are frozen during complex differentiation; the actual sharp
event footprints are treated separately in Section 5 below.

Let \(B_A\) be (1) of
[rough_berezin_attachment.md](rough_berezin_attachment.md).
A sufficient common canonical row, column and rooted bound on
the derivative in (11) is
\[
 B_+=B_A+144e^{128a_+}(\mu+1).
\tag{14}
\]
Indeed its \(GG\) block is zero, its two crossing blocks are the
original ones, and its \(DD\) block is
\(\mathcal A_{DD}+(\mu-1)I\). The on-site constant and its full
scalar coefficient are included in (14).

The exact scalar logarithm, with its branch fixed by (11), is
\[
 \log\frac{p_G}{p_+}
   =-\frac12\int_0^1
       \operatorname{Tr}\bigl(
          \mathcal A_t^{-1}\partial_t\mathcal A_t\bigr)\,dt .
\tag{15}
\]
Every derivative entry has at least one endpoint in \(D\).
In the trace sum, charge that endpoint. There are \(12N_D\)
possible scalar endpoints and at most two endpoint choices.
The full row/column budgets, with products of the complete
coefficient envelopes, give
\[
 \left\|
 \operatorname{Tr}(\mathcal A_t^{-1}\partial_t\mathcal A_t)
             \right\|_{\rm coefficient}
 \le24N_D\Lambda_{+,{\rm row}}B_+ .
\tag{16}
\]
Each trace atom is the connected union of the inverse support
and derivative support at their common endpoints; the closed
chain retains its actual rough anchor. In particular (16)
does not sum over all exterior diagonal sites at a fixed cost.

The exact root-product rule gives, in addition,
\[
 \left\|\log(p_G/p_+)\right\|_{\rm root}
 \le\frac12 B_+
       (\Lambda_{+,{\rm root}}+\Lambda_{+,{\rm row}}).
\tag{17}
\]
Here root norms are full canonical matrix-entry sums, so taking
the trace does not add another spinor-color factor.
All constants already include the scalar-entry conversion.

Define only the numerical per-rough-site cost
\[
 C_+=12\Lambda_{+,{\rm row}}B_+ .
\tag{18}
\]
The complete ordered exponential of the actual logarithm then proves
\[
 \boxed{\left\|p_G/p_+\right\|_{\rm coefficient}
                         \le e^{C_+N_D}.}
\tag{19}
\]
All scalar constants are retained. Every logarithm atom can be
assigned to the first rough core containing one of its derivative
endpoints. Its remaining support is kept in the joined component.
The same bound \(C_+\) consequently applies to the complete lists
assigned to a specified core, with its own rough-site count.
For \(D=\varnothing\), the derivative, logarithm and cost vanish,
and the ratio is exactly one.

## 4. Exact sourceful identities and the opposite compensation

Let \(K=C\mathcal A\), \(K_+=C\mathcal A_+\), and keep the full
left source \(j^T\lambda\), all retained fields and every original
external mark. For any complete polynomial \(P\),
\[
\boxed{\begin{split}
 &\int d_C\lambda\,
          e^{-\lambda^TK\lambda/2+j^T\lambda}P(\lambda;\eta)\\
 &=\int d_C\lambda\,
          e^{-\lambda^TK_+\lambda/2+j^T\lambda}
       \exp\left[\frac{\mu}{2}\lambda_D^TC_D\lambda_D\right]
                                                P(\lambda;\eta).
\end{split}}
\tag{20}
\]
This is an identity before all compact integrations. The
complete opposite quadratic is present on the right.
At the same fine radius \(h\), its exact canonical coefficient
budget is
\[
 \left\|\frac{\mu}{2}\lambda_D^TC_D\lambda_D\right\|_h
       \le6\mu h^2N_D,\qquad
 \left\|\exp\left[\frac{\mu}{2}\lambda_D^TC_D\lambda_D\right]\right\|_h
       =(1+\mu h^2)^{6N_D}\le e^{6\mu h^2N_D}.
\tag{21}
\]
The pinned charge matrix permutes scalar coordinates with unit
phases, so each complete row contributes one unit in this count.
This is the same fixed charge convention used in the C12
source-forest notes. The full finite exponential is kept.

There is a useful version that explicitly keeps the physical rough
polynomial of the preceding note. Let \(R_D\) be its equation (4)
and retain its complete \(V_G\). Exact good Gaussian completion gives
\[
\begin{split}
 &\int d_C\lambda\,
 e^{-\lambda^TK\lambda/2+j^T\lambda+V_G+V_D}\\
 &=p_+\,
    e^{-j_G^TK_{GG}^{-1}j_G/2}\,
       \frac{p_G}{p_+}\,
 \mathbb E_G\!\left[
 e^{V_G(\xi-K_{GG}^{-1}j_G)}
 R_D(\xi-K_{GG}^{-1}j_G;\chi,\eta)\right],
 \quad \mathbb E_G(\xi\xi^T)=K_{GG}^{-1}.
\end{split}
\tag{22}
\]
All source and marked arguments of \(V_G\) are unchanged in this
notation. The common good contact, all translated interaction
terms, and every original source coefficient remain inside the
actual gauge integration. Formula (22) trades the good Pfaffian
for a full positive scalar reference and the local coefficient
cost (19). It does not invoke any physical rough inverse.

Equivalently, in the complete Schur formula of the preceding
note, its physical Schur matrix is
\(C_D(\mathcal A_{D,+}-\mu I)\).
The rough integral can therefore be taken against the
nonvanishing auxiliary Gaussian \(C_D\mathcal A_{D,+}\), with
the opposite exponential (21) and the exact original effective
source and entire translated polynomial inside it.
This is an auxiliary normalization only. If the physical Schur
matrix is singular, the exact compensation still produces its
zero empty coefficient and all nonzero saturated coefficients.

The original composed kernel prefactor and all normalized gauge
kernels multiply (20)--(22) unchanged. Using (20) and using
(22) are two exact organizations of the same functional; one
does not count both their compensations a second time.

## 5. Root and actual cut-footprint accounting

At a fixed geometry, multiplying the radius-preserving rough
polynomial by the ratio (19) gives the anchored bound
\[
 \left\|\frac{p_G}{p_+}R_D\right\|_{{\rm anchored},4a_+}
 \le\exp\{N_D[
 18B_Ah^2+12hB_J+B_V+C_++4a_+(k+1)]\}.
\tag{23}
\]
Each logarithm atom from (15) is attached at a rough endpoint.
For several rough components, retain the complete chains and
join their full overlapping supports before any compact
integration. Neither the ratio nor a Schur chain is replaced
by a product of isolated-core values.

There is a finite geometric budget for the physical membership
footprints, separate from holomorphic coefficient differentiation.
Keep \(r=4R+4\) from the collar proof. A bad predicate is an
original fundamental plaquette or interlevel comparison from
[curved_grouped_fermion_mean.md, equation (4)](../../curved_grouped_fermion_mean.md).
The latter compares one level-\(t+1\) edge with exactly three
level-\(t\) straight edges. Its closed fundamental comparison word
has fine-cover length
\[
 3^{t+1}+3\cdot3^t=2\cdot3^{t+1}\le2L,\qquad 0\le t<k.
\tag{24a}
\]
Its two interlevel endpoint connectors add at most two vertices.
A first-level fundamental plaquette has length four.
Consequently \(4L\) bounds each complete predicate and its endpoint
connectors for \(L\ge3\). This is not the \(16L\) bound for a pair
of full history-average words: that separate bound is already in
the matrix atoms and their inverse supports. If a predicate meets
a grouped cell, its physical variables are
therefore contained within eight grouped-cell steps of that cell.
Deciding whether a fine site belongs to \(D\) reads such
predicates out to cell distance at most \(r+8\).

For a declared connected coefficient support \(Y\), adjoin these
entire membership footprints at every membership label it reads,
and the corresponding interlevel root connectors. The enlarged
support is connected. One explicit common size and incidence
bound is
\[
 K_{\rm cut}=(k+1)L^4(2r+21)^4.
\tag{24}
\]
The size count uses at most \((2r+17)^4\) grouped cells per label,
each with at most \((k+1)L^4\) sites. For a specified final root,
at most \((k+1)L^4(2r+19)^4\) possible old anchors can acquire
it; (24) exceeds both counts. The extra two cells cover the
original cell-boundary and root-connector conventions.

Thus
\[
 |Y_{\rm enlarged}|\le K_{\rm cut}|Y|,\qquad
 a_{\rm cut}=a_+/K_{\rm cut}
\tag{25}
\]
preserves the original row/column support-weight budget, and
multiplies a rooted budget by at most \(K_{\rm cut}\).
This is a bound on complete real indicator footprints with their
formal frozen labels. It does not assert holomorphic dependence
of a sharp indicator or identify the polynomials of different
cut geometries. Moving-domain or contour identities still have
to keep the actual original domain factors.

Let \(q_{{\rm compact},+}\) be a proved per-original-bad-cell
charge for the actual positive scalar weight including \(p_+\).
Use the same core graph
\(\Delta=(16R+17)^4-1\), whose original collars are disjoint,
and the same bound \(N_D\le L^4(8R+9)^4 n\) for \(n\) core cells.
The new decorated-core bound is
\[
\begin{split}
 q_{1,+}=q_{{\rm compact},+}\exp\{L^4(8R+9)^4[
 18B_Ah^2+12hB_J+B_V+C_++4a_+(k+1)]\}.
\end{split}
\tag{26}
\]
Expanded membership footprints may overlap other components;
they are joined as full supports, with every original label kept.
No new removed-Hessian rank or independent rare event is assigned
to that enlargement. Here is the anchored-root sum afresh, so no
root-incidence factor is silently dropped. For each completed
decoration let \(Z\) be its entire enlarged coarse-cell support and
let \(w\) be its complete coefficient-envelope weight. From (25),
the anchored \(4a_{\rm cut}\) sum is bounded by the previous
anchored \(4a_+\) sum before enlargement. At any specified anchor \(x\),
\[
 \sum_{\text{anchor }x}w e^{4a_{\rm cut}|Z|}
          \le\frac{q_{1,+}}{1-\Delta^2q_{1,+}}.
\tag{26a}
\]
Every such connected \(Z\) contains its anchor. If it also contains
a final root \(z\), then
\(|Z|\ge\operatorname{dist}_{\rm cell}(x,z)+1\).
Therefore
\[
\begin{split}
 \sum_{Z\ni z}w e^{2a_{\rm cut}|Z|}
 &\le\sum_x e^{-2a_{\rm cut}\operatorname{dist}_{\rm cell}(x,z)}
                   \sum_{\text{anchor }x}w e^{4a_{\rm cut}|Z|}.
\end{split}
\tag{26b}
\]
This gives
\[
 \epsilon_+
 =\left(\frac{1+e^{-2a_{\rm cut}}}
              {1-e^{-2a_{\rm cut}}}\right)^4
                  \frac{q_{1,+}}{1-\Delta^2q_{1,+}},
 \qquad \Delta^2q_{1,+}<1.
\tag{27}
\]
The explicit test of the preceding note, with \(a_{\rm cut}\)
and \(q_{1,+}\), suffices for its overlap-tree bound.
No extra \(K_{\rm cut}\) occurs in (27), because (26a)--(26b)
start from the full enlarged anchored sum. The factor in (25)
is needed only when converting a preexisting rooted bound directly;
that alternative conversion is not used in (26a)--(26b).
The change of support exponent and the scalar ratio cost are
both stated, rather than attributed to an unchanged old bound.

## 6. What this improvement closes and what remains open

The exterior good Pfaffian has now been traded, algebraically
and in the complete fixed-geometry coefficient norm, for a
positive full auxiliary reference with only a local rough-volume
cost. The physical opposite quadratic, full scalar constant,
all source contacts, all higher interactions and all singular
physical fibers remain exactly.

The same-measure compact charge \(q_{{\rm compact},+}\) in
(26) has not been proved by positivity alone. Neither have the
later normalized good-Gaussian radius test, physical original
source transport, transported bare-mass test, or full signed
terminal normalization. The new comparison therefore supplies a
constructive mixed-region input without claiming complete C14,
C15, or a critical trajectory.
