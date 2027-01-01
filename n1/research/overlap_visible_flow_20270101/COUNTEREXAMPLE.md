# A missed sample changes the last pivot

Use the [flat ordered spinor coordinates](../overlap_reading_fit_20270101/ReadingFit/Coordinates.lean). Write $D_n$ for the normalized flat columns. The proof applies to any symbol at the prescribed origin, including the actual Taylor table of the kernel at every allowed box size. The freedom used below is the choice of linear incoming columns. There is no assumption here that an interacting, gauge-invariant history has these columns.

## Two modifications

The [three coordinates](VisibleFlow/Six.lean) all have two spinor slots of colour zero. The derivative acts in direction zero on the first slot only.

| Coordinate | Doubled weight | Spins | Derivative order | Phase |
| --- | ---: | --- | ---: | ---: |
| $p_6$ | 6 | $(0,1)$ | 0 | $-1$ |
| $p_8$ | 8 | $(0,1)$ | 1 | $-1$ |
| $q_8$ | 8 | $(0,2)$ | 1 | $+1$ |

Define $U v=v_{p_6} e_{q_8}$ and $L w=w_{p_8}e_{p_6}$. Thus $LU=0$ and $UL\ne0$. Use the [incoming columns](VisibleFlow/Spill.lean)
$$
B_6=D_6+D_8U,\qquad B_8=D_8+D_6L,\qquad B_j=D_j\quad(j\ne 6,8).
$$

The $D_8U$ term vanishes in the complete readings through seven by normalization, even though the sample at $q_8$ has the opposite phase to its input. At eight, the incoming $B_8$ itself respects the rotation everywhere, since $L$ connects two equal phases. Thus every incoming column passes the test at its own weight. The whole family passes the common test at seven and fails full-array intertwining even there. See [`reflects_seven`, `missed` and `not_symmetric`](VisibleFlow/Opposite.lean).

## What elimination sees

The installed sixth column is $B_6$. In the fit at eight the lower list includes the unshifted sixth column. Decompose
$$
B_8 w=B_6 Lw+D_8(I-UL)w .
$$
The second term is zero on the entire lower list, including the profile terms. By [uniqueness of the lower fit](VisibleFlow/Eliminate.lean) the first term is subtracted exactly. The computed last pivot is $I-UL$ with inverse $I+UL$. In particular, [all required pivots succeed](VisibleFlow/Pivot.lean). With $Q$ the spin, [the commutator](VisibleFlow/Error.lean) at $q_8$ is
$$
\big((I-UL)Qw-Q(I-UL)w\big)_{q_8}=2 w_{p_8}.
$$

Choose $w_{p_8}=1$ and insert just this row at the unshifted top position. [`pick`](VisibleFlow/Single.lean) reads the pivot in the same output row. Its profile multiplier is $z^0=1$ for every $z$. Thus [`two` and `fails`](VisibleFlow/Missing.lean) detect the error on the full matrix for **any** finite set of profile positions. This disproves the proposed weakening even with invertibility and exact top-column covariance. No necessity assertion is made for individual sample entries under stronger hypotheses on the history.
