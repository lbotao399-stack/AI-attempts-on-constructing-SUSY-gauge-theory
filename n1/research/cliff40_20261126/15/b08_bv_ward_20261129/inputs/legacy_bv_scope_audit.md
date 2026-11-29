# Existing BV results and the finite Wilson data still needed

Author: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
All three source files below are copied byte-for-byte from PR 219.
They are read to establish scope; their regulator is not substituted
for the original Wilson thermal measure.

| Input | Stated domain | Data not supplied for this pilot |
|---|---|---|
| `joint_bv.md` | Classical action near the trivial configuration on a periodic torus; Lie-algebra gauge potential; gauge-fixed continuum-block action | Global compact Wilson links with the original Wilson action, antiperiodic gluino, bare mass and original local variation |
| `finite_volume_quantum_bv.md` | Quantum BV action as a germ near the vacuum, based on that joint classical action; a chosen constant-sector quantum density | Equality of the global physical Wilson measure and source coefficients; volume-uniform control of the chosen quantum data |
| `rigid_susy_qme.md` | Native periodic four-corner regulator at odd period, identity chart and a finite coupling expansion | The same Wilson–Majorana action, same thermal spin structure and mass, same measure and same separated source prescription |

The first source states its classical master equation and the required
rigid gauge/translation ghost terms in its own conventions. The second
explicitly chooses quantum density and local canonical coordinates,
and states that matching physical four-dimensional Schwinger functions
and controlling the quantum data uniformly remain open. The third
uses a different native physical boundary and a perturbative
construction. These are substantive differences in hypotheses.

The companion finite Wilson calculation instead constructs an
antifield-linear Hamiltonian for the already specified odd Wilson
variation. Its globally defined Haar/Berezin BV Laplacian includes
the noncommuting link-frame term. The first commuting-SUSY-ghost
coefficient reproduces the original action defect and its complete
source Ward identity. It does not assert a vanishing quantum master
defect or use the native results to erase that defect.

For an exact Wilson quantum master completion with this physical
boundary, one would have to supply and verify the actual following
data in one convention:

1. The complete antifield and ghost dependence and its relation to
   the original physical measure at zero antifields and ghosts.
2. The first-ghost antifield coefficient and its divergence, whose
   source response must remain the same ordered original Ward law.
3. The higher-ghost gauge, translation and open-algebra terms, with
   the actual finite Wilson variation and antiperiodic continuation.
4. A globally compatible density or semidensity and its quantum
   correction, including chart changes and the Haar terms.
5. An exact source-preserving block and all induced coefficients,
   followed, if an approximation is made, by an error estimate
   relative to the original complete `c_2` and response determinant.

These data cannot be inferred from a classical or local quantum
master action belonging to another regulator. More directly, when
the original physical action, measure and first antifield coefficient
are held fixed, the zero-antifield first-SUSY-ghost defect is already
`-exp(-S_total) Q_xi S_total`. In this pilot `xi` and `eta` are
external parameters: the BV Laplacian pairs only the original physical
fields with their antifields. Under that convention, terms of higher
degree in `xi` cannot change its first coefficient. Terms of physical
antifield degree at least two contribute after one BV Laplacian at
positive antifield degree, so cannot change this zero-antifield
coefficient either. An enlarged ghost phase space could add new
ghost-divergence terms; those are additional data to specify and match,
not a consequence of this pilot. A proposed exact vanishing would
therefore need a demonstrated change in the first variation, measure
or extended breaking sector, together with its required physical
matching. None is presumed here.

The exact block in this packet is valid for the defect density whether
or not it vanishes. It transports the original Ward identity and all
source contacts; it does not turn the explicit Wilson breaking into
an exact finite-spacing supersymmetry.

Immutable source blobs:

- `joint_bv.md`: `510430adf9926041e4d03df7f3427b0c2d6029c2`.
- `finite_volume_quantum_bv.md`: `acab60ad474ea3705e1be3e651ffa492fde6d361`.
- `rigid_susy_qme.md`: `db63feb7e1c8b1d0191e3794f867dfa49d63e4dd`.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
