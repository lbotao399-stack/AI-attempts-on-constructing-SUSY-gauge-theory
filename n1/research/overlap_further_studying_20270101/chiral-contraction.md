# An all-weight constraint on the first physical lowering map

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless selected AP theory and
the physical hypotheses of [Filtered multiplication](filtered.md),
[Unequal distances](unequal-scales.md) and [the three moving
insertions](three-masses.md). These include the original field,
current, charge, expansion and selection hypotheses, including
zero energy. Use the filtered cancellation of
[Physical §§1,4,5](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
on the cuts under consideration. The low list comparison is
needed here only to exclude odd graded classes of dimension
at most $17/2$ and to supply the two descendants of the mass.
We require no table of the other ranks at high weight.

Let $E$ be the cohomology of the physical associated graded,
$d_1$ its first lowering differential, $S_0$ the action of the
graded mass and $\xi$ the separated chiral square in the same
units. Write
\[
        K=\ker(S_0:E\to E)/\operatorname{im}S_0.
\]
Here $S_0^2=0$ since the separated square has no top class.
The first differential commutes with $S_0$. The assertion is
that there is an odd linear map $h_K$ on $K$, changing
$(N,r)$ by $(4,3)$, with
\[
         \boxed{\qquad d_1 h_K+h_K d_1=-\xi\,1_K .\qquad}          \tag{1}
\]
In particular for $\xi\ne0$ the **actual** first lowering on
$K$ is exact in every weight. No assertion that a homotopy
on all microscopic fields squares to zero or strictly commutes
with multiplication is required. The physical input for this
distinction is the two successive four-point comparisons below.
The result does not assume an identification with the formal
multiplication or secondary operator of [Deformation](deformation.md).

## 1. From the separated fields to a linear relation

Use the entire physical space including the unit. Denote by $L$
a single filtered chain representative for multiplication by
the closed mass $S$. Use the same representative on all subcuts.
It shifts $n$ by zero and has dimension shift at most three.
For a map $D$ put $\partial D=qD-(-1)^{|D|}Dq$. We will use
three odd filtered maps $H_0,H_1,H_2$, of dimension shift
at most $11/2$, raising $n$ by $1/2$ with the charge of a
primitive for the square. They satisfy
\[
 \begin{split}
           \partial H_i &=L^2-\xi\,1,\\
     L H_{i+1}-H_i L &=\partial B_i,\qquad i=0,1 .                  \tag{2}
 \end{split}
\]
Here $B_i$ has dimension shift at most eight. It would
suffice in the second equation to have a boundary after
taking the top. [Three masses](three-masses.md) proves
the required version with this **top** interpretation.
The use of distinct homotopies allows the two adjacent
comparisons to be made at different scales. One comparison
alone would give invariance of the kernel for one homotopy
and of the image for a possibly different one.

For precision, take (2) on any required bounded set of
input cuts with the larger output cuts for the displayed
compositions. The maps may be chosen simultaneously by
linear algebra. Indeed all equations for their matrix
entries have finite support, with $L$ and $q$ fixed. The
top version is also linear, including the auxiliary
unknowns $B_i$. If every finite subsystem is solvable,
a linear combination of the rows vanishing on the left
vanishes on the right. Extend the resulting linear
functional on the row span to the vector space of finite
rows and evaluate at the coordinate vectors. This gives
the solution without a uniform bound in the cut.

## 2. Eliminate the ordinary exact pairs before taking a symbol

Choose filtered contractions to a minimal space whose
underlying graded vector space is $E$. Denote the resulting
charge by $d$, inclusion by $i$, projection by $p$, and
contracting map by $s$. Thus
\[
 pi=1,\quad qs+sq=1-ip,\quad ps=si=s^2=0 .
\]
These are the usual triangular eliminations on each cut.
One can split the pairs of the top differential first,
extend the section and eliminate them by their actual
images under $q$. The change of the image basis from
the chosen top images is triangular with strictly
lower terms, hence invertible, and sending each such
image to its paired input gives the contraction on
this summand. To see the complementary projection
explicitly extend $s$ by zero on the surviving lifts
and paired inputs. Then $sqs=s$ and $1-qs-sq$ is
an idempotent commuting with $q$ with the prescribed
leading image. These choices give the indicated side
conditions. The contraction lowers the dimension bound
by $1/2$ and raises $n$ by $1/2$. All choices can be
made homogeneous for the compact symmetries.

Define on this space
\[
        A=pLi,\qquad T_j=pH_j i-pLsLi,\qquad P=ip.
\]
One has exactly
\[
        [d,A]=0,\qquad \{d,T_j\}=A^2-\xi\,1 .                       \tag{3}
\]
Indeed $\partial(LsL)=L(1-P)L$. On the top denote
$T_j$ by $t_j$ and $A$ by $S_0$. By the second line
of (2),
\[
                     S_0 t_{j+1}=t_j S_0,\quad j=0,1 .             \tag{4}
\]
Here is the check of the correction to the homotopy.
Work just at the top, suppress top marks and use $d=0$
there. The difference between the two sides is
\[
 p\big(LP H_{j+1}-H_j P L-LP LsL+LsL P L\big)i.
\]
The unprojected difference $p(LH_{j+1}-H_jL)i$
vanishes by (2). Using $1-P=qs+sq$, the two remaining
terms from the first two summands are
$-pLsL^2 i+pL^2sLi$ since $\partial H=L^2$ on top.
To cancel them in the last two summands, use $P=1-qs-sq$
and $pLq=qLi=0$. The extra terms are
$pLs q LsLi-pLsL q sLi=0$. This proves (4).

Consequently $t_1$ carries $\ker S_0$ into itself by
$j=0$, and carries $\operatorname{im}S_0$ into itself
by $j=1$. Define $h_K$ by $t_1$. The first possible
decrease beyond the leading shifts in the minimal
space is four in $N$ by the charge congruence. Taking
the term four below the top in (3) gives
\[
      d_1 t_1+t_1 d_1=S_0 A_1+A_1 S_0-\xi\,1 ,
\]
where $A_1$ shifts $N$ by $-2$. In particular $S_0 A_1$
vanishes **after** passing to $K$. This proves (1).
The subtraction $-pLsLi$ is essential even if the
sphere homotopies themselves have no projected top.
No well-defined action of $A_1$ on $K$ has been used.

## 3. Rank consequences and scope

Fix the invariant $3N-4r$ and any preserved spin multiplicity.
Let $k_j$ denote the dimensions on $K$ in ascending steps of
$(4,3)$, starting at the lowest possible grade, with zeros
at missing grades. For $\xi\ne0$ the rank out of grade $j$
towards the preceding grade is
\[
             b_0=0,\qquad b_{j+1}=k_j-b_j .                         \tag{5}
\]
This follows by exactness of $d_1$ on $K$, including at
a last nonzero grade. The rank in the full physical $E$
at that position is at least $b_j$. The recurrence applies
with gaps and to infinite chains since $N$ is bounded below.
If a realization of (1) with $h_K^2=0$ is desired for
$\xi\ne0$, set $r_*=-h_K/\xi$ and replace $r_*$ by
$r_*d_1 r_*$. The anticommutator with $d_1$ is unchanged
and the new square is zero since
$d_1 r_*^2 d_1=(1-r_*d_1)r_*d_1=0$.
This change is on $K$ only.

At weight four, if $S_0 C_4=0$, then $C_4$ is a class
of $K$ and no lower target is present. Its preimage
under $d_1$ is forced. If instead $S_0 C_4$ spans $Z$,
these two lines disappear already in forming $K$.
Equation (1) then leaves the decision about them to
additional product tests such as [Second arrow](second-arrow.md).
Exactness on $K$ is distinct from exactness of $d_1$ on
$E$, and neither (1) nor (5) supplies the value of $\xi$.

[Linear checks](test_np_chiral_contraction.py) test the
projection correction, the two different commutations and
the rank recurrence.
