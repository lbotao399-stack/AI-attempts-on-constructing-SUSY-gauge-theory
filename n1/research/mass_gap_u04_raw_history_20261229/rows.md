# Transporting actual source lines on a recorded history

[Overview](README.md) · [Law](law.md) · [Flags](transfer.md)

## 1. The entries

Use [the original slot order and colour matrices](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
and [the adjoint algebra](../mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointAlgebraU01.lean).
For a positive link $e=(x,\mu)$ let $d_e=-1$ if
$x_\mu+1=k$ in zero-based coordinates on a side $k$ torus,
and $d_e=1$ otherwise. Use this convention in **all four**
directions. A backward traversal uses the inverse of the stored
positive link and the same $d_e$. If the ordered route $p$ consists
of $(e_j,b_j)$ where $b_j$ denotes reversal, its colour matrix is

$$
 C(p,U)=\left(\prod_j d_{e_j}\right)
        \operatorname{Ad}\left(\prod_j U(e_j)^{(-1)^{b_j}}\right).
$$

[ForwardWalk](ForwardWalk.lean) constrains the endpoint succession
and proves the transformation of the ordered product. For $p$ from
$x$ to $y$, the operator transports the vector at $y$ to the frame
at $x$. With $U^g(e)=g(x)U(e)g(x+\mu)^{-1}$,

$$
 C(p,U^g)\operatorname{Ad}(g(y))
   =\operatorname{Ad}(g(x)) C(p,U).
$$

[ForwardColour](ForwardColour.lean) also proves multiplication
under concatenation, both unitary identities, and the adjoint
formula under reversal. These use the specified real
$i$-Pauli matrix elements. The route in the endpoint theorem
is a walk. Mere measurability and boundedness of a word in links
can be proved without the endpoint hypothesis.

## 2. Changes of size, masks and waves

A finite branch selector may inspect the entire earlier record.
[ForwardSelect](ForwardSelect.lean) proves that selection from a
finite list of bounded measurable components remains bounded
and measurable. For different input and output rosters, let $s_e$
select the route at the fixed pair $(x,y)$ in branch $e$. The
stencil of [ForwardStencil](ForwardStencil.lean) has colour block

$$
 B_{xy}(\omega)=\exp(z/2)\sum_e w_e(\omega,x,y)
     C\big(p_e(x,y,s_e(\omega,x,y)),U(\omega)\big).
$$

The real weights include all deterministic column units in the
application. For example the measured column of
[the physical observer](../mass_gap_physical_observer_and_spectral_boundary_20261229/XuGap/Sprint07PhysicalObserver.lean)
has the factor $b^{3/2}$ in $w_e$ and the fitted wave $z$ in
the exponential. No condition that the path weights sum to
one is used for this finite transport statement. It is required
separately for the Jensen estimate of a normalized column.

[ForwardGauge](ForwardGauge.lean) uses endpoint maps $a,b$ into the
roster of the link array. Suppose the rotated record gives the
rotated links, the selected routes coincide with the original ones,
their endpoints are $a(x),b(y)$, and the weights are unchanged.
For the spin-blind lift $\widehat B$ and the sitewise frame
$G_g$, this gives
$\widehat B' G_{g\circ b}=G_{g\circ a}\widehat B$.
The identity composes when the intermediate frames agree.
[ForwardUnitary](ForwardUnitary.lean) proves the frame unitary
and transforms a test row by right multiplication with the
adjoint frame. It is the application's responsibility to check
these transformation hypotheses for the chosen branch law.

## 3. Paired rows and the event envelope

The lift has entries $\delta_{\alpha\beta}B_{xa,yb}$.
[ForwardSpin](ForwardSpin.lean) proves reality and intertwining
of every spin matrix. In particular the same real stencil commutes
with chirality and with the antilinear partner
$u\mapsto\overline{u}J$. [ForwardRows](ForwardRows.lean) composes
these facts through any finite sequence of stages, with no rank
condition. Chiral signs, paired order and multiplicities are
preserved. A measurable test row with bounded components and sign
keeps those properties at the new finite stage. Bounds here can
depend on the stage and sizes.

For the resulting ordered list $Y$, write $N_m,H_m,R_m$ for the
physical full occupation norm, the unscaled inserted norm and
the positive reading of [the paired calculation](../mass_gap_u04_complete_sea_20261229/README.md).
All carry the same gauge weight and partition denominator.
For every measurable event $A$ and $0\le m\le1$,
[ForwardEnvelope](ForwardEnvelope.lean) yields

$$
 \mathbb P_m(A)\le\int_A N_m\,d\mu\le\int_A H_m\,d\mu
      \le\int_A R_m\,d\mu=\Lambda_m(A).
$$

For comparison after a later draw the list has been fixed
before that draw. For the bound alone it may instead be defined
on the full history. This distinction keeps correlations
between the event, predictor, path choice and output rows.
