# Two physical letters and the direction of the factor

This is a conditional formal answer to question 3 of
[issue 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). Compare Lemma 3 and
Proposition 4 in the [leaf questions note, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/leaf_questions_20261230/README.md#L84-L104),
the [mixed prescription, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/mass_gap_d01_common_residual_trajectory_20261229/products.md)
and the [contact calculation, §§2 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/overlap_contact_is_lower_20261230/README.md#L175-L189).
The last distinguishes the normalization of a raw
coefficient from the normalization of an ordered letter.

## An alternative hypothesis on the prescriptions

The two-letter case has weight six. Keep the order of
the two letters. In the convention of the contact
calculation each ordered letter contributes
$\sqrt{1-m}$, so converting the same ordered coefficient
back to the positive-mass **raw** prescription multiplies
it by $(1-m)^{-1}$. A constant contraction disappears
after taking the centered observable. A positive mass
degree lowers the remaining weight below six. No
invariant field coefficient survives there.

Precisely, [Scaled](Scaled.lean) can use the assumption
that for all late periods and all sufficiently late
cutoffs at each such period, simultaneously on $T$,

$$
 R^A_{iN}(v)_{\emptyset}
 -(1-m_{iN})^{-1}R^0_{iN}(v)_{\emptyset}
 \ \in\ \mathrm{polyDim}\ 5.
$$

The weight bound has to hold for the *same label* on
both sides. It is a condition on the chosen lifts,
not a conclusion from two separate coefficient estimates.
It implies the weaker condition `ScaledTop` on their
classical quotients. More generally the argument uses

$$
 L^A_{iN}=u_{iN}L^0_{iN},\qquad
 u_{iN}\longrightarrow 1\quad(N\to\infty)
$$

at each sufficiently large $i$, with a real multiplier.
One may use $u=1$ for prescriptions already synchronized
in the same raw convention. For the two-letter convention
[Units](Units.lean) uses the everywhere defined real
function $1/\max(1/2,1-m_{iN})$. It is bounded by two,
agrees exactly with the desired multiplier on every
late row tail, and tends to one by the trajectory
assumptions. The value at early cutoffs is immaterial.
[Maps](maps.md) treats compatibility with two null spaces.

## The equivalence for a specified label

Fix $s$ and *any* $V$. Under `Aligned X D`,
`FixedReadings P`, `FreeLimit P E`, `ScaledTop X u` and
`Unity u`, [`Aligned.plus_iff`](Either.lean) gives

$$
 \mathrm{PlusInA}(X,s,V)
 \ \Longleftrightarrow\ \mathrm{StrongZero}(X,s,V).
$$

The right side uses mass zero in the entire witness
identity, with the same label and the same normalization
$Z$. Both sides use actual iterated limits. This implies
[the plus clause](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean#L96-L111), whose
conclusion asks only for the weaker smallness condition.
There is no `CarriesPlus` hypothesis here. The theorem
transports a witness if one exists.

* A witness at either mass bounds the corresponding
  bare pair readings. For each probe use the fixed
  ordinary bound, the small witness error and even
  exchange. At zero use ordinary comparison as well.
  [FromProbes](FromProbes.lean) applies
  [recovery](tests.md) on that side. Bounded pair
  readings suffice to obtain bounded exact solutions,
  without convergence of the solutions.
* If $L^A x=w$ then $L^0(u x)=w$. Conversely a bounded
  solution $y$ at zero gives $x=u^{-1}y$ at positive
  mass. The inverse is used only where $u$ is nonzero,
  and is eventually bounded. The direction of the
  multiplier in this substitution matters.
* For a fixed separated word with one open slot, let
  $H,A$ be its zero and residual mass readings as
  functionals of the slot. For each basis vector $e$,
  $uH(e)-A(e)=u(H(e)-A(e))+(u-1)A(e)$ tends to zero
  **on each late row**, by ordinary comparison, the
  fixed reading bound and the row limit of $u$.
  [FixedPeriod](FixedPeriod.lean) and
  [SlotTransfer](SlotTransfer.lean) then give the same
  conclusion on $x_{iN}$ by a finite basis expansion.
  The resulting difference is precisely the two bare
  insertions, by the exact solution identities.
* The ordinary comparison on $V$ has the same rowwise
  conclusion. Subtract the two errors from one witness
  identity to obtain the other, with the same row
  limits. The bounded solutions themselves need have
  no row limits.

The common leading prescription is a sufficient route.
[Six tests](tests.md) gives a separate criterion under
the named positive normalization and allows disagreement
of the leading maps. Neither route derives the mixed
bounds for the actual interacting theory.
