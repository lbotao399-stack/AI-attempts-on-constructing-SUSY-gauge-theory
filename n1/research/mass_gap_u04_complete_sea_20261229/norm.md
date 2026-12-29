# Positive bounds for the whole retained vector

[Results](README.md) · [Expansion](response.md) · [Histories](events.md)

## 1. The coefficients in the norm

Fix one draw. Use the signed rows of [Insertion](insertion.md).
The lists may have dependent or coincident rows. Ordering signs
are retained before taking squared norms.

For a ket $F$, a bra $a$, and an output list $l$ of paired
chiral rows define $N_F(l,a)$ as the sum of squared absolute
coefficients obtained by retaining $a$ and choosing at each
output either nothing, its first centered slot, its partner
slot, or both. In the last case apply $L_x$. This is
[`fullSquares`](../mass_gap_u02_occupied_20261228/TwinNorm.lean).
A complete pair sign does not affect the square.

We also allow a list $j$ of single inputs. Before the output
choices, apply either the first or the partner slot at **each**
position of $j$, and sum over both choices at every position.
Write $M_F(l,j,a)$ for this squared norm, including the output
sum. The definition is [`mixed`](RetainedSlots.lean), with
$M_F(l,[],a)=N_F(l,a)$. An individual fixed input orientation
has its squared norm bounded by this sum.

## 2. Making complete pairs compulsory

Put $O_l(A)=P_{0,[],l}(A)$ in [the three-list notation](response.md).
We need the exact identity
$$
 N_W(l,b_A)=O_l(A)^2
$$
on the massless ket. For $A=[]$ this follows from
the [existing unit identity](../mass_gap_u02_occupied_20261228/PairEnergy.lean).
To impose another compulsory pair one can use
a finite difference. For any $F$ and $a$,
[`duplicate_output`](RetainedRepeat.lean) gives
$$
 N_F(x+x+l,a)+N_F(l,a)
    =2\big(N_F(x+l,a)+N_F(l,L_x a)\big).
$$
Indeed repeated identical individual slots vanish. The two ways
to choose both slots from two different occurrences have equal
squares. This accounts for the extra two compulsory terms.
Apply this formula with $F=W$, $a=b_A$. If
$u=O_l(A)$ and $v=O_l(x+A)$, the two augmented optional
readings are $u+v$ and $u+2v$ because $L_x^2=0$. Thus
$$
 2N_W(l,L_xb_A)=(u+2v)^2+u^2-2(u+v)^2=2v^2.
$$
Induction proves [`fixed_square`](RetainedSquare.lean).
At rank change the argument is unchanged.

The same file proves equality of the single-occupation norms
under the paired conjugation `Mates`. Subtract the empty and
both-occupied squares from the full square on $x+l$. The
remaining $2uv$ is shared equally, so
$$
 N_W(l,X(x)b_A)=O_l(A) O_l(x+A).
$$
Here $X(x)$ means $X$ on the first row of $x$.

## 3. All input splittings

For each assignment of the positions of $j$ to two ordered
sublists $B,C$, let $B+C=j$ denote this assignment only.
The positions in the original list need not be consecutive.
The exact mixed identity is
$$
 M_W(l,j,b_A)=
   \sum_{B+C=j} O_l(B+A)\,O_l(C+A).
$$
For the induction move the last single input $x$ to the
optional outputs. Its empty and both-occupied terms are
$M_W(l,j,b_A)$ and $M_W(l,j,b_{x+A})$, leaving the desired
two single terms. In the product of the two optional readings,
the corresponding subtraction leaves exactly the two assignments
of $x$. This is [`split_optional`](RetainedAssign.lean) and
[`mixed_square`](RetainedIdentity.lean).

## 4. Positive mass

For $a,b,c,d,t\ge0$,
$$
 \sqrt{ab}+t\sqrt{cd}\le
        \sqrt{(a+tc)(b+td)}.
$$
Squaring leaves $t(\sqrt{ad}-\sqrt{bc})^2\ge0$.
The [root estimates](RetainedRoots.lean) also give the
[triangle inequality](RetainedTriangle.lean) for the
square root of the occupation sum. Apply this inequality to
the two terms of the insertion recursion. Use the displayed
root bound on each assignment separately, with $t=m$.
At the empty microscopic list start with §3 and
$\sqrt{\sum u_i}\le\sum\sqrt{u_i}$ for $u_i\ge0$.
This proves [the estimate](RetainedEstimate.lean) with any
additional compulsory complete list. For the original $p_*$
and $A=[]$, [transfer of the product](RetainedTransfer.lean)
and [the physical degree bound](RetainedPhysical.lean) yield
$$
 \begin{aligned}
 \sqrt{M_{V_m}(l,j,1)}
 &\le\sqrt{M_{W_m}(l,j,1)}
 \le\sum_{B+C=j}\sqrt{P_m(B)P_m(C)},\\
 p_m&\le\sqrt{N_{V_m}(l,1)}
 \le\sqrt{N_{W_m}(l,1)}
 \le P_m(\varnothing)=W_m(T_1(l)1).
 \end{aligned}
$$
The first inequality in the second line keeps the empty
coordinate. The degree bound uses
$0\le\sqrt{1-m}\le1$. The endpoints
[`retained_chain` and `physical_mixed`](RetainedOriginal.lean)
are in the original normalization before gauge integration.
For one line, if its empty and complete coefficients are
$p,q>0$ and the singleton coefficients vanish, the unscaled
norm is $\sqrt{p^2+q^2}<p+q$. Thus equality in the last
norm bound cannot be used at positive mass.

## 5. An exterior coordinate

Introduce one additional paired output $x$. Multiplication by
the first exterior generator keeps precisely the two choices
with its first slot empty. Define $D_F$ as the sum of their
squares with all other outputs included. It is
$N_F(l,1)+N_F(l,X(x')1)$ where $x'$ denotes the partner row.
For a single chosen orientation use the exact $uv$ formula
of §2 at the base of the positive mixing argument. This
[sharper single estimate](RetainedSingle.lean) avoids a factor
of two from summing the two input orientations.

Let $P_l$ denote the positive reading with output list $l$
and the full microscopic frame. The complete mass product has
real coefficients and is paired with itself. Thus the two
single sectors again have equal squared norm. It follows that
$$
 D_{V_m}\le D_{W_m}
 \le P_l(\varnothing)^2+P_l(\varnothing)P_l([x])
 =P_l(\varnothing)P_{x+l}(\varnothing).
$$
[Direction](RetainedDirection.lean) proves the two upper
bounds with common right side. The first comparison uses
the two degree bounds there. The coordinate description
is in a paired output frame. Identifying another exterior
direction with this coordinate requires the corresponding
paired change of frame and its normalization.
