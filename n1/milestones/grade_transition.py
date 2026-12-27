"""Append-only reviewed grading transitions, initially Map 1.14.0.

The immutable Map 1.13.0 implementation remains separate.  Later stages use
this engine with one independently reviewed descriptor/receipt per version.
An unreviewed replay is always a proposed candidate, never a publication.
"""
from __future__ import annotations

import copy
import json
from datetime import date
from fractions import Fraction as F
from pathlib import Path, PurePosixPath
import re
import runpy

FIRST_VERSION = '1.14.0'
ACTIVE = ('wilson_majorana', 'adjoint_overlap')
REASON = ('Cross-family reviewed non-default partial grades on existing route(s); '
          'no criterion, status, weight, or completed-weight change.')
COMPLETION_STAGES = {
    '1.20.0': (('adjoint_overlap', 'F02', F(2)),),
    '1.21.0': (('adjoint_overlap', 'F04', F(1)), ('adjoint_overlap', 'F08', F(2))),
    '1.22.0': (('adjoint_overlap', 'F03', F(1)), ('adjoint_overlap', 'F07', F(1))),
    '1.24.0': (('adjoint_overlap', 'F10', F(2)),),
    '1.29.0': (('adjoint_overlap', 'F09', F(2)),),
    '1.31.0': tuple(('adjoint_overlap', atom, F(1)) for atom in ('D12', 'E09', 'E11', 'F06')),
    # Exact four-leaf reviewed frontier.
    '1.30.0': tuple(('adjoint_overlap', atom, F(weight)) for atom, weight in (
        ('D03.2.2', '6/5'), ('D09', '2'), ('F01', '1'), ('F05', '2'))),
}
COMPLETION_REASONS = {
    '1.20.0': ('Cross-family reviewed completion of existing adjoint overlap F02; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.21.0': ('Cross-family reviewed completion of existing adjoint overlap F04 and F08; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.22.0': ('Cross-family reviewed completion of existing adjoint overlap F03 and F07; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.24.0': ('Cross-family reviewed completion of existing adjoint overlap F10; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.29.0': ('Cross-family reviewed completion of existing adjoint overlap F09; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.31.0': ('Cross-family reviewed completion of existing adjoint overlap D12, E09, E11 and F06; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.30.0': ('Cross-family reviewed completion of the four existing adjoint overlap local hierarchy and '
               'physical operator obligations; no criterion, weight, route, or scoring-rule change.'),
}
COMPLETION_KEYS = {'hypothesis_checks', 'excluded_claims', 'next_action'}
# Exact signed scientific review preserved in #968; the receipt records the scope adjudication.
F09_129_ORIGIN = 'd66dfdfc182861d55ea0725a51779b3faa8653a5:n1/research/overlap_adjoint_20261205/'
F09_129_PROOF = F09_129_ORIGIN + 'np-same-chiral-surface-filter-proof-dec27.md'
F09_129_SCOPE = F09_129_ORIGIN + 'overlap_common_charges_cross_family_review_dec26.md'
F09_129_HELD = ["D06.2","D09","D11","E07.2","E11","E12.2","E13.2","E14.2","E15.2","E16.2","F01","F05","F06"]
# Exact #980 scientific authorization: exact source/receipt pins are now pinned below.
# Once authorized, each atom maps to a dictionary with proof source IDs ->
# (blob SHA, PR number, exact proof section), review source ID/blob/PR,
# receipt ID, exact reviewer name and families, and review_sections.
# Distinct scope sources and receipts remain required; no shared exception is
# authorized by this skeleton.
AUTH_130 = {'D03.2.2': {'proofs': {'9327f144481ac45a29055df2d0aa0bca40092993:n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md': ('405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2',
                                                                                                                                                   952,
                                                                                                                                                   'Theorems '
                                                                                                                                                   '1,3,4,5: '
                                                                                                                                                   'short-distance '
                                                                                                                                                   'invertible '
                                                                                                                                                   'coordinates, '
                                                                                                                                                   'reflected '
                                                                                                                                                   'Gram '
                                                                                                                                                   'and '
                                                                                                                                                   'conserved '
                                                                                                                                                   'current '
                                                                                                                                                   'line '
                                                                                                                                                   'uniqueness.'),
                        'c36e0b4c5cb1fb13f1e180425c78e3ab6bfc5bc6:n1/research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md': ('674823e519b703f01a1f50f78ac91f3258a65b38',
                                                                                                                                                    951,
                                                                                                                                                    'Theorem '
                                                                                                                                                    '1, '
                                                                                                                                                    '(15), '
                                                                                                                                                    'Corollary '
                                                                                                                                                    '1 '
                                                                                                                                                    'and '
                                                                                                                                                    '(15b): '
                                                                                                                                                    'exact '
                                                                                                                                                    'physical '
                                                                                                                                                    'null '
                                                                                                                                                    'quotient, '
                                                                                                                                                    'derivative/profile '
                                                                                                                                                    'identities '
                                                                                                                                                    'and '
                                                                                                                                                    'admitted '
                                                                                                                                                    'retained-level '
                                                                                                                                                    'labels.'),
                        'f23a36a2d1f6bc8ac34d4471d4d6321bbd58ad79:n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md': ('9619a59c52f07cfea9d24405b46bfa1a675e0575',
                                                                                                                                                 955,
                                                                                                                                                 'Theorem '
                                                                                                                                                 '2(a,b,c), '
                                                                                                                                                 '(9)–(12): '
                                                                                                                                                 'same-trajectory '
                                                                                                                                                 'lower '
                                                                                                                                                 'physical '
                                                                                                                                                 'comparison, '
                                                                                                                                                 'bounded '
                                                                                                                                                 'coordinates, '
                                                                                                                                                 'onto '
                                                                                                                                                 'quotient '
                                                                                                                                                 'and '
                                                                                                                                                 'exact '
                                                                                                                                                 'separated '
                                                                                                                                                 'correspondence.')},
             'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-D03-2-2-dec27.md',
                        'ec76de7dba97662265106eca141da2f7c50c554d',
                        980,
                        6517896318,
                        'OpenAI Dot GPT-6 /root/944_ward_math',
                        'OpenAI GPT-6',
                        'Anthropic Claude',
                        '§5, all five unchanged D03.2.2 clauses; §1 actual proof/author pins; signed different-family '
                        'scientific reviewer, exact root-recorder receipt.')},
 'D09': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorems '
                                                                                                                                          '1–3, '
                                                                                                                                          'equations '
                                                                                                                                          '(1)–(7), '
                                                                                                                                          'Theorem '
                                                                                                                                          '4, '
                                                                                                                                          '§8 '
                                                                                                                                          'electric '
                                                                                                                                          'limitation: '
                                                                                                                                          'all-weight '
                                                                                                                                          'operator '
                                                                                                                                          'realization, '
                                                                                                                                          'dense '
                                                                                                                                          'energy '
                                                                                                                                          'graph '
                                                                                                                                          'domain '
                                                                                                                                          'and '
                                                                                                                                          'graded '
                                                                                                                                          'spacelike '
                                                                                                                                          'locality.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-D09-dec27.md',
                    'a22c0cf2a16629c381af5bcb5ee32cd174ac7859',
                    980,
                    6517896399,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§2, unchanged D09 clauses 1–3; §1 exact repaired #971 author proof; signed different-family '
                    'scientific reviewer, exact root-recorder receipt.')},
 'F01': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorem '
                                                                                                                                          '2 '
                                                                                                                                          '(5), '
                                                                                                                                          'Theorem '
                                                                                                                                          '3(c), '
                                                                                                                                          'Theorem '
                                                                                                                                          '4(b,c) '
                                                                                                                                          '(9)–(10): '
                                                                                                                                          'all-weight '
                                                                                                                                          'common '
                                                                                                                                          'physical '
                                                                                                                                          'current '
                                                                                                                                          'distributions, '
                                                                                                                                          'full '
                                                                                                                                          'spinor '
                                                                                                                                          'localized '
                                                                                                                                          'operators '
                                                                                                                                          'and '
                                                                                                                                          'energy '
                                                                                                                                          'graph '
                                                                                                                                          'estimates.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-F01-dec27.md',
                    '74145f31a10c9641ffb3ca5d4bb48083f9a9066e',
                    980,
                    6517896530,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§3, unchanged F01 clauses 1–2; §1 exact repaired #971 author and inherited current pins; signed '
                    'different-family scientific reviewer, exact root-recorder receipt.')},
 'F05': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorems '
                                                                                                                                          '2,3(c),4(a,b,c) '
                                                                                                                                          '(5),(8)–(10), '
                                                                                                                                          'Corollary '
                                                                                                                                          '1 '
                                                                                                                                          '(28): '
                                                                                                                                          'full '
                                                                                                                                          'local '
                                                                                                                                          'invariant '
                                                                                                                                          'domain '
                                                                                                                                          'and '
                                                                                                                                          'exact '
                                                                                                                                          'interleaved '
                                                                                                                                          'charge-product '
                                                                                                                                          'graph-limit '
                                                                                                                                          'exchange.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-F05-dec27.md',
                    'a48d89d360433cc401e2b4d1c2672db531005386',
                    980,
                    6517896621,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§4, unchanged F05 clauses 1–3; §1 exact repaired #971 author proof and inherited graph/product '
                    'limits; signed different-family scientific reviewer, exact root-recorder receipt.')}}
HELD_130 = ["D01.2", "D06.2", "D08", "D11", "D12", "E07.2", "E08.2", "E09", "E10.2", "E11",
            "E12.2", "E13.2", "E14.2", "E15.2", "E16.2", "F06"]
AUTH_131 = {'D12': {'proofs': {'911e15e7618d82a0f2feb996392779b66af75e72:n1/research/overlap_adjoint_20261205/overlap_d12_cross_family_review_dec26.md': ('d868659401bd5926a53f16614e93ca3e43dc8198',
                                                                                                                                               982,
                                                                                                                                               'Proposition '
                                                                                                                                               '1, '
                                                                                                                                               '§§1–4: '
                                                                                                                                               'supported '
                                                                                                                                               'selection '
                                                                                                                                               'with '
                                                                                                                                               'simultaneous '
                                                                                                                                               'Lusin '
                                                                                                                                               'continuity, '
                                                                                                                                               'all-field '
                                                                                                                                               'boundary '
                                                                                                                                               'and '
                                                                                                                                               'charge '
                                                                                                                                               'transfer, '
                                                                                                                                               'and '
                                                                                                                                               'unchanged '
                                                                                                                                               'D12 '
                                                                                                                                               'criteria.'),
                    '79cb259c89e4fb2b066f55442cf0a778c28eb202:n1/research/overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md': ('f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5',
                                                                                                                                                   986,
                                                                                                                                                   '§§1–4: '
                                                                                                                                                   'adopt '
                                                                                                                                                   'the '
                                                                                                                                                   'restricted-measure '
                                                                                                                                                   'support, '
                                                                                                                                                   'realizability '
                                                                                                                                                   'by '
                                                                                                                                                   'central-vector '
                                                                                                                                                   'expectations '
                                                                                                                                                   'in '
                                                                                                                                                   'the '
                                                                                                                                                   'original '
                                                                                                                                                   'representation, '
                                                                                                                                                   'and '
                                                                                                                                                   'all '
                                                                                                                                                   'three '
                                                                                                                                                   'D12 '
                                                                                                                                                   'clauses.')},
         'review': ('79cb259c89e4fb2b066f55442cf0a778c28eb202:n1/research/overlap_adjoint_20261205/pr982-D12-proposition1-independent-frozen-ACCEPT-dec27.md',
                    'fb67fd6bbf994af4d837adfd59931ee410a4e2e4',
                    986,
                    6518083036,
                    'OpenAI Dot GPT-6 /root/944_ward_scope',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§1 Proposition 1 support refinement, §2 pinned inputs, and exact assessment of all three '
                    'unchanged D12 clauses.')},
 'E09': {'proofs': {'351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md': ('033ce6d20691f5d7dcf0cb69eda3142b63755f15',
                                                                                                                                             953,
                                                                                                                                             '§§1–5, '
                                                                                                                                             'equations '
                                                                                                                                             '(1)–(8): '
                                                                                                                                             'finite '
                                                                                                                                             'current '
                                                                                                                                             'mixing '
                                                                                                                                             'and '
                                                                                                                                             'line, '
                                                                                                                                             'physical '
                                                                                                                                             'units, '
                                                                                                                                             'common '
                                                                                                                                             'product '
                                                                                                                                             'hierarchy '
                                                                                                                                             'and '
                                                                                                                                             'prescription '
                                                                                                                                             'scope.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_normalization_dec26.md': ('fde0603d4a872a79d59330396ea202445539385f',
                                                                                                                                                      953,
                                                                                                                                                      '§§1–5, '
                                                                                                                                                      'equation '
                                                                                                                                                      '(1): '
                                                                                                                                                      'physical '
                                                                                                                                                      'normalized '
                                                                                                                                                      'opposite '
                                                                                                                                                      'flux '
                                                                                                                                                      'transformation '
                                                                                                                                                      'with '
                                                                                                                                                      'arbitrary '
                                                                                                                                                      'distant '
                                                                                                                                                      'spectators; '
                                                                                                                                                      'exact '
                                                                                                                                                      'coefficient '
                                                                                                                                                      'and '
                                                                                                                                                      'common '
                                                                                                                                                      'modulus.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_local_dec26.md': ('1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1',
                                                                                                                                              953,
                                                                                                                                              '§§1–5, '
                                                                                                                                              'equation '
                                                                                                                                              '(12): '
                                                                                                                                              'actual '
                                                                                                                                              'localized '
                                                                                                                                              'flux '
                                                                                                                                              'extraction '
                                                                                                                                              'and '
                                                                                                                                              'spectator-independent '
                                                                                                                                              'estimate '
                                                                                                                                              'at '
                                                                                                                                              'fixed '
                                                                                                                                              'period.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-E09-dec27.md',
                    'fc4708c72732cbf24ac3b5c109362569c6bb782a',
                    989,
                    6518088097,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 E09 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')},
 'E11': {'proofs': {'351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md': ('edab90a8a9682744de1942fb76ac6a3278f9a0cc',
                                                                                                                                                  953,
                                                                                                                                                  'Proposition '
                                                                                                                                                  'and '
                                                                                                                                                  '§§1–4: '
                                                                                                                                                  'separated '
                                                                                                                                                  'equations '
                                                                                                                                                  'in '
                                                                                                                                                  'the '
                                                                                                                                                  'full '
                                                                                                                                                  'physical '
                                                                                                                                                  'polynomial '
                                                                                                                                                  'and '
                                                                                                                                                  'auxiliary '
                                                                                                                                                  'list, '
                                                                                                                                                  'exact '
                                                                                                                                                  'deletion '
                                                                                                                                                  'and '
                                                                                                                                                  'their '
                                                                                                                                                  'sums.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_breaking_dec26.md': ('477bdb1d3696b666bd5bb1da8248c4c04b4c15c4',
                                                                                                                                                 953,
                                                                                                                                                 '§§3–5, '
                                                                                                                                                 'equations '
                                                                                                                                                 '(9)–(10): '
                                                                                                                                                 'direct '
                                                                                                                                                 'opposite-charge '
                                                                                                                                                 'bound '
                                                                                                                                                 'and '
                                                                                                                                                 'physical '
                                                                                                                                                 'normalized '
                                                                                                                                                 'conservation '
                                                                                                                                                 'at '
                                                                                                                                                 'each '
                                                                                                                                                 'period '
                                                                                                                                                 'and '
                                                                                                                                                 'on '
                                                                                                                                                 'four-space.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md': ('033ce6d20691f5d7dcf0cb69eda3142b63755f15',
                                                                                                                                             953,
                                                                                                                                             '§4, '
                                                                                                                                             'equation '
                                                                                                                                             '(8): '
                                                                                                                                             'conserved '
                                                                                                                                             'physical '
                                                                                                                                             'current '
                                                                                                                                             'combination '
                                                                                                                                             'against '
                                                                                                                                             'all '
                                                                                                                                             'products '
                                                                                                                                             'of '
                                                                                                                                             'the '
                                                                                                                                             'common '
                                                                                                                                             'hierarchy.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-E11-dec27.md',
                    'a908627008915bad0e5ce044be45c588c8e0b455',
                    989,
                    6518088177,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 E11 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')},
 'F06': {'proofs': {'82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_ward_dec26.md': ('607f2d52319db1f4cb2e03dc23d88e2f89852852',
                                                                                                                                        981,
                                                                                                                                        '§§1–4, '
                                                                                                                                        'equations '
                                                                                                                                        '(1)–(5): '
                                                                                                                                        'exact '
                                                                                                                                        'charge '
                                                                                                                                        'derivations '
                                                                                                                                        'and '
                                                                                                                                        'product '
                                                                                                                                        'Ward '
                                                                                                                                        'brackets '
                                                                                                                                        'on '
                                                                                                                                        'completed '
                                                                                                                                        'local '
                                                                                                                                        'products.'),
                    '82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_cone_dec26.md': ('bcb145815c642316efb7af87b585df84a3adaf51',
                                                                                                                                        981,
                                                                                                                                        '§§1,3,4, '
                                                                                                                                        'equation '
                                                                                                                                        '(6): '
                                                                                                                                        'positive-form '
                                                                                                                                        'descent, '
                                                                                                                                        'graph '
                                                                                                                                        'product '
                                                                                                                                        'and '
                                                                                                                                        'Euclidean '
                                                                                                                                        'charge '
                                                                                                                                        'insertion '
                                                                                                                                        'commutator.'),
                    '82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_fields_dec26.md': ('ba569a56e10b303433ddcf7913b4a5b994c8d2b9',
                                                                                                                                          981,
                                                                                                                                          'Theorem '
                                                                                                                                          'and '
                                                                                                                                          '§§1–4, '
                                                                                                                                          'equation '
                                                                                                                                          '(1): '
                                                                                                                                          'unique '
                                                                                                                                          'local '
                                                                                                                                          'odd '
                                                                                                                                          'action '
                                                                                                                                          'of '
                                                                                                                                          'either '
                                                                                                                                          'chirality '
                                                                                                                                          'in '
                                                                                                                                          'every '
                                                                                                                                          'finite '
                                                                                                                                          'field '
                                                                                                                                          'dimension.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-F06-dec27.md',
                    '7d8ea69a3ae1ea86503ec73d8131f2ab35652e82',
                    989,
                    6518088230,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 F06 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')}}
HELD_131 = [x for x in HELD_130 if x not in {"D12", "E09", "E11", "F06"}]
# The one explicitly mixed stage uses a single joint cross-family receipt.
# Other stages retain their own distinct completion-review guards.
MIXED_128 = (
    ('adjoint_overlap', 'D03.2.2', F(6, 5), 'partial'),
    ('adjoint_overlap', 'D04.2', F(4, 5), 'complete'),
    ('adjoint_overlap', 'D07.2', F(4, 5), 'complete'),
    ('adjoint_overlap', 'D10.2', F(8, 5), 'complete'),
)
MIXED_128_REASON = ('Cross-family reviewed partial grade on D03.2.2 and completion of existing adjoint overlap '
                    'D04.2, D07.2 and D10.2; no criterion, weight, route, or scoring-rule change.')
SCHEDULE_128_REVIEW = '3c9b014d31aa13bc3e9c410446842cf9cca94cd9:n1/research/overlap_adjoint_20261205/overlap_schedule_review_claude_dec26.md'
SCHEDULE_128_ORIGINS = {
    'schedule': '690e8d8e13649a4c33da63ef1cf564dcaf9dfb7d',
    'joint_schedule': '50cb16c8193adf2cec89e1b2b0b6bd06c5418099',
}
# Only the exact proof package affirmed by PR 945 may discharge the four
# named obligations. The shared receipt cannot authorize an unrelated leaf.
SCHEDULE_128_REQUIRED = {
    'D03.2.2': {'schedule_' + n for n in ('bands', 'stationary', 'step', 'tangent', 'ratio', 'common', 'columns',
                                         'products', 'derivatives', 'limits', 'translations')},
    'D04.2': {'joint_schedule_' + n for n in ('table', 'passage', 'local', 'ordinary', 'contacts', 'variation',
                                             'sewing', 'limits')} | {'schedule_products', 'schedule_translations'},
    'D07.2': {'joint_schedule_' + n for n in ('halves', 'offsets', 'limits', 'contacts', 'sewing')} | {'schedule_reflection'},
    'D10.2': {'joint_schedule_' + n for n in ('volume', 'limits', 'sewing')} | {'schedule_common', 'schedule_limits', 'schedule_translations'},
}
SCHEDULE_128_BLOBS = {
    'schedule_bands': '74bd292239c35addb62e0774ca61a0914f78a452',
    'schedule_stationary': '2aed01970a66f66d323d33ed362d1e66aabe5280',
    'schedule_step': '6733e4b85872a5f19ef58c725d7b51242c4d2bd8',
    'schedule_tangent': 'ffd0ec4dda00d0dd630947703869f086a53e975a',
    'schedule_ratio': 'da2614105c391e79be4e5a213805338f0ff91923',
    'schedule_common': 'c07cdcd69795530093b3566ba10ce8640ca61923',
    'schedule_columns': '0af3494e8e99bbc22130965f8848da43fbe0af50',
    'schedule_products': '6e9b4c707fe61b3e652d119cd70eb058fc749b41',
    'schedule_derivatives': 'fbdcb76d2c635202ced943ba9b9ca62f88abf29e',
    'schedule_limits': '6cb1cb6755310124994ad9b99596bf95b2c66336',
    'schedule_translations': '5f988c639db34254db83b538ce41e709b3d2a66e',
    'schedule_reflection': 'beb174559c379ad9e4ffc9b8e89671e49aeee1ba',
    'joint_schedule_table': 'e740066ac9bbe1c41b68ec70286c9397fefc5486',
    'joint_schedule_passage': '38643b7d3b4d7afff33f193983795526fad3569c',
    'joint_schedule_local': 'b2fa9955f2a05b98345fa2e6112b989148dfae21',
    'joint_schedule_ordinary': '661f48fbbcb25b807c71b6268f17e5e6370aefa1',
    'joint_schedule_contacts': '24bc7c181e95df09246f538a18e4f703027665f6',
    'joint_schedule_variation': '12bdbf486f0432f8c14c37b4f4e2107536bf0b27',
    'joint_schedule_sewing': '599d8226d8e7f5990d673531c3631825515b9c8b',
    'joint_schedule_limits': '61cffc261002b5877ff8a6035100c614e8fbff8b',
    'joint_schedule_volume': '48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2',
    'joint_schedule_halves': '9488b30ffc1686bfc4ad72498be5cf0289237307',
    'joint_schedule_offsets': 'bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b',
}
def schedule_128_proof(name):
    kind = 'joint_schedule' if name.startswith('joint_schedule_') else 'schedule'
    return SCHEDULE_128_ORIGINS[kind] + ':n1/research/overlap_adjoint_20261205/overlap_' + name + '_dec26.md'

# These immutable proof records are globally assessed already, but are not
# in the frozen F10 closure references. Map 1.24 credits only the newly
# reviewed closure of F10, not a newly discovered mathematical theorem.
F10_REQUIRED_PROOFS = frozenset({
    'e6c74f97cff343d1b7793235e10b51cb221604a7:n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md',
    '048558646bdc30e3eb482544af1bbd858d85ad4b:n1/research/overlap_adjoint_20261205/overlap_stress_generators_dec26.md',
})
HEX = re.compile(r'[0-9a-f]{40}\Z')
VERSION = re.compile(r'1\.([1-9][0-9]*)\.0\Z')
DOCS = ('README.md', 'assessment.json', 'catalog.md', 'ledger.json', 'obstructions.md',
        'revisions.md', 'scope_audit.md', 'workflow.md')
PLAN_KEYS = {'version', 'predecessor', 'date', 'timezone', 'human_operator',
             'implementation_author', 'implementation_authors', 'source_main', 'archive',
             'sources', 'decisions', 'refused', 'reviewed_paths'}
DECISION_KEYS = {'atom', 'route', 'weight', 'prior_grade', 'grade', 'status', 'grade_basis',
                 'review', 'reviewer', 'reviewer_family', 'author_family', 'review_sections',
                 'review_receipt', 'proofs', 'proof_sections'}
SOURCE_KEYS = {'id', 'path', 'commit', 'blob_sha', 'kind', 'pull_request', 'availability', 'url'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _version(value):
    require(isinstance(value, str) and VERSION.fullmatch(value), 'invalid grade transition version')
    return int(value.split('.')[1])


def _sha(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def _text(value):
    return isinstance(value, str) and bool(value.strip())


def _path(value):
    return (isinstance(value, str) and value and not value.startswith('/')
            and '\\' not in value and all(x not in ('', '.', '..') for x in value.split('/')))


def family(value):
    """Do not count a new model/version label within one provider family twice."""
    require(_text(value), 'missing review model family')
    word = value.casefold()
    names = [name for name, pattern in (
        ('openai', r'\bopenai\b|\bgpt(?:\b|[-0-9])|\bcodex\b|\bastra\b'),
        ('anthropic', r'\banthropic\b|\bclaude\b|\bopus\b|\bsonnet\b'),
        ('google', r'\bgoogle\b|\bgemini\b|\bantigravity\b'),
    ) if re.search(pattern, word)]
    require(len(names) == 1, 'unknown or ambiguous review model family: ' + value)
    return names[0]


def _unique(values, message):
    require(isinstance(values, list) and all(isinstance(x, str) for x in values)
            and len(values) == len(set(values)), message)


def _object(pairs):
    result = {}
    for key, item in pairs:
        require(key not in result, 'duplicate JSON key: ' + key)
        result[key] = item
    return result


def plan_path(api, version):
    require(_version(version) >= _version(FIRST_VERSION), 'not an incremental grade version')
    return Path(api['HERE']) / 'grade_transitions' / ('map_' + version.replace('.', '_') + '.json')


def plan(api, version=FIRST_VERSION):
    """Read the exact stage descriptor; source/review pin checks occur on replay."""
    if version == '1.31.0':
        require(AUTH_131 is not None, 'Map 1.31 scientific authorization is pending')
    if version == '1.30.0':
        require(AUTH_130 is not None, 'Map 1.30 scientific authorization is pending')
    raw = plan_path(api, version).read_bytes()
    obj = json.loads(raw, parse_float=F, object_pairs_hook=_object)
    require(isinstance(obj, dict) and set(obj) == PLAN_KEYS, 'invalid grade transition descriptor fields')
    require(obj['version'] == version and _version(obj['predecessor']) == _version(version)-1,
            'nonsequential grade transition')
    require(date.fromisoformat(obj['date']).isoformat() == obj['date'], 'invalid assessment date')
    require(obj['timezone'] == 'UTC' and _text(obj['human_operator']) and _text(obj['implementation_author']),
            'missing human operator, author, or UTC date')
    _unique(obj['implementation_authors'], 'duplicate implementation authors')
    require(obj['implementation_authors'] and all(_text(x) for x in obj['implementation_authors']),
            'missing implementation author lanes')
    main = obj['source_main']
    require(isinstance(main, dict) and set(main) == {'commit', 'tree'}
            and all(_sha(value) for value in main.values()), 'invalid actual source main')
    archive = obj['archive']
    required = {'n1/milestones/' + name for name in DOCS} | {
        'coordination/project.json', 'coordination/assessment.json', 'COORDINATION.md'}
    require(isinstance(archive, dict) and required <= set(archive)
            and all(_path(p) and _sha(v) for p, v in archive.items()), 'incomplete or invalid history archive')
    _unique(obj['reviewed_paths'], 'duplicate reviewed path')
    require(obj['reviewed_paths'] and all(_path(p) for p in obj['reviewed_paths'])
            and {'n1/milestones/ledger.json', 'n1/milestones/assessment.json', 'coordination/project.json'}
            <= set(obj['reviewed_paths']), 'missing reviewed candidate documents')
    _unique(obj['refused'], 'duplicate refused decision')
    require(isinstance(obj['sources'], dict) and bool(obj['sources']), 'missing source records')
    require(isinstance(obj['decisions'], list) and bool(obj['decisions']), 'missing approved decisions')
    return obj


def history_dir(api, predecessor):
    _version(predecessor)
    return Path(api['HERE']) / 'history' / ('map_' + predecessor.replace('.', '_'))


def archive_relative(path):
    """Original repository path → relative path inside frozen history."""
    require(_path(path), 'invalid archive source path')
    if path in {'n1/milestones/' + name for name in DOCS}:
        return PurePosixPath(path).name
    special = {'coordination/project.json': 'project.json',
               'coordination/assessment.json': 'coordination_assessment.json',
               'COORDINATION.md': 'COORDINATION.md'}
    return special.get(path, 'programs/' + path)


def _original(name):
    if name in DOCS:
        return 'n1/milestones/' + name
    special = {'project.json': 'coordination/project.json',
               'coordination_assessment.json': 'coordination/assessment.json',
               'COORDINATION.md': 'COORDINATION.md'}
    return special.get(name, name)


def baseline(api, name, version=FIRST_VERSION):
    """Read a byte-pinned frozen predecessor JSON (ledger, assessment, project)."""
    descriptor = plan(api, version)
    original = _original(name)
    return api['pinned_document'](history_dir(api, descriptor['predecessor']) / archive_relative(original),
                                  descriptor['archive'][original])


def _pins(api):
    return runpy.run_path(str(Path(api['HERE']) / 'grade_transition_pin.py'))


def _read_prior(api, descriptor):
    archive_dir = history_dir(api, descriptor['predecessor'])
    for original, digest in descriptor['archive'].items():
        archived = archive_dir / archive_relative(original)
        require(api['git_blob'](archived.read_bytes()) == digest, 'changed frozen predecessor file: ' + original)
    old = baseline(api, 'ledger.json', descriptor['version'])
    assessment = baseline(api, 'assessment.json', descriptor['version'])
    require(old['map_version'] == assessment['map_version'] == descriptor['predecessor']
            and assessment['assessment_state'] == 'reviewed'
            and old['scoring_revision']['review_status'] == old['scoring_revision']['distinct_code_review'] == 'accepted',
            'predecessor must be an accepted canonical map')
    # The immutable prior review/program guard runs separately on the archived
    # 1.13 snapshot, not against newly changed live program bytes. Also demand
    # exact regenerated prior accounting from the current unchanged old branch.
    require((api['exact_json'](api['assess_graded'](old)) + '\n').encode()
            == (archive_dir / 'assessment.json').read_bytes(),
            'frozen predecessor assessment does not replay byte for byte')
    return old, assessment


def _source_ids(api, descriptor, ledger):
    held = {item['id']: item for item in ledger['evidence']}
    require(len(held) == len(ledger['evidence']), 'duplicate frozen evidence ID')
    old_ids = set(held)
    refs = {}
    for name, src in descriptor['sources'].items():
        require(isinstance(src, dict) and set(src) == SOURCE_KEYS, 'invalid source record fields')
        require(_path(src['path']) and src['path'].startswith('n1/research/')
                and name == PurePosixPath(src['path']).name and _sha(src['commit']) and _sha(src['blob_sha'])
                and src['id'] == src['commit'] + ':' + src['path']
                and src['availability'] == 'assessed_main' and src['kind'] in ('proof_note', 'scope_review')
                and type(src['pull_request']) is int and src['pull_request'] > 0
                and src['url'] == 'https://github.com/' + ledger['repository'] + '/blob/' + src['id'].replace(':', '/', 1),
                'invalid source identity or scope: ' + name)
        sid = src['id']
        require(api['git_blob']((Path(api['HERE']).parents[1] / src['path']).read_bytes()) == src['blob_sha'],
                'changed grade source bytes: ' + name)
        if sid in held:
            require(held[sid] == src, 'changed frozen source record: ' + sid)
        else:
            require(not any(s['path'] == src['path'] and s['blob_sha'] == src['blob_sha']
                            and s['availability'] == 'assessed_main' for s in held.values()),
                    'duplicate previously registered proof bytes: ' + name)
            held[sid] = src
            ledger['evidence'].append(copy.deepcopy(src))
            if src['commit'] not in ledger['main_evidence_commits']:
                ledger['main_evidence_commits'].append(src['commit'])
        refs[name] = sid
    return held, old_ids, refs


def _pending(api, version):
    descriptor = plan(api, version)
    pin_api = _pins(api)
    root = Path(api['HERE']).parents[1]
    pin_api['verify_sources'](descriptor, root=root)
    old, old_assessment = _read_prior(api, descriptor)
    ledger = copy.deepcopy(old)
    held, old_ids, ids = _source_ids(api, descriptor, ledger)
    prior = old['scoring_revision']
    ledger['scoring_revision_history'].append(copy.deepcopy(prior))
    main = descriptor['source_main']
    ledger.update(map_version=version, assessment_date=descriptor['date'], assessment_timezone=descriptor['timezone'],
                  assessed_main=main['commit'], assessed_main_tree=main['tree'])
    ledger['scoring_revision'] = revision = dict(
        from_map_version=descriptor['predecessor'], to_map_version=version, kind='graded_scope_reassessment',
        date=descriptor['date'], timezone=descriptor['timezone'], human_operator=descriptor['human_operator'],
        implementation_author=descriptor['implementation_author'], review_status='pending', distinct_code_review='pending',
        parent_commit=main['commit'], previous_assessed_main=old['assessed_main'], source_main=main['commit'],
        previous_ledger_blob=descriptor['archive']['n1/milestones/ledger.json'],
        previous_assessment_path='history/map_' + descriptor['predecessor'].replace('.', '_') + '/assessment.json',
        previous_assessment_blob=descriptor['archive']['n1/milestones/assessment.json'],
        criteria_and_decisions_blob=api['git_blob'](plan_path(api, version).read_bytes()),
        previous_route_scores_rational=old_assessment['route_scores_rational'],
        previous_main_only_route_scores_rational=old_assessment['main_only_route_scores_rational'],
        accounting_change_reason=(MIXED_128_REASON if version == '1.28.0' else COMPLETION_REASONS.get(version, REASON)), prior_graded_revision=copy.deepcopy(prior),
        arithmetic_receipt=ids[descriptor['decisions'][0]['review']], proof_decisions=[],
    )
    leaves = {part['id']: (part, weight) for m in ledger['milestones'] for part, weight in api['atomic_entries'](m)}
    require(len(leaves) == 103 and sum((weight for _, weight in leaves.values()), F(0)) == 100,
            'wrong original atomic frontier or weight budget')
    require(set(descriptor['refused']) <= set(leaves), 'unknown refused atom')
    authorized = COMPLETION_STAGES.get(version, ())
    completion = bool(authorized)
    if completion:
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions']) == authorized,
                'unexpected authorized completion frontier for ' + version)
    if version == '1.31.0':
        require(set(AUTH_131) == {'D12', 'E09', 'E11', 'F06'} and descriptor['refused'] == HELD_131,
                'Map 1.31 exact authorization or held frontier changed')
    if version == '1.30.0':
        require(set(AUTH_130) == {x[1] for x in authorized} and descriptor['refused'] == HELD_130,
                'unexpected Map 1.30 exact authorization or held frontier')
    if version == '1.29.0':
        require(descriptor['refused'] == F09_129_HELD, 'unexpected held frontier for Map 1.29')
    if version == '1.28.0':
        require(tuple((row['route'], row['atom'], F(row['weight']), row['status'])
                      for row in descriptor['decisions']) == MIXED_128,
                'unexpected authorized mixed frontier for Map 1.28')
        require(descriptor['refused'] == ['D11', 'E07.2', 'E11', 'E12.2', 'E13.2', 'E14.2', 'E15.2', 'E16.2'],
                'unexpected held frontier for Map 1.28')
    if version == '1.23.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E13.2', F(8, 5)),),
                'Map 1.23 authorizes only E13.2 partial grade reassessment')
    if version == '1.25.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E10.2', F(4, 5)),),
                'Map 1.25 authorizes only E10.2 partial grade reassessment')
    if version == '1.26.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E08.2', F(8, 5)),),
                'Map 1.26 authorizes only E08.2 partial grade reassessment')
    if version == '1.27.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E15.2', F(4, 5)),),
                'Map 1.27 authorizes only E15.2 partial grade reassessment')
    accepted, used = set(), set()
    completion_reviews, completion_receipts = set(), set()
    for row in descriptor['decisions']:
        completion = bool(authorized) or (version == '1.28.0' and row.get('status') == 'complete')
        require(isinstance(row, dict) and set(row) == DECISION_KEYS | (COMPLETION_KEYS if completion else set()), 'invalid decision fields')
        atom, route = row['atom'], row['route']
        target = route, atom
        require(target not in accepted and route in ACTIVE and atom in leaves and atom not in descriptor['refused'],
                'duplicate, refused or ineligible decision: ' + repr(target))
        accepted.add(target)
        part, weight = leaves[atom]
        state = part['routes'][route]
        if completion:
            require(((route, atom, weight) in authorized or
                     (version == '1.28.0' and (route, atom, weight, 'complete') in MIXED_128)) and weight == F(row['weight'])
                    and row['status'] == 'complete' and state['status'] == 'partial'
                    and F(row['prior_grade']) == api['grade_of'](state) == F(3, 4)
                    and F(row['grade']) == 1 and api['on_main'](state, held)
                    and all(k in state for k in api['GRADE_FIELDS'])
                    and state['grade_review']['evidence'], 'completion requires reviewed authorized partial 3/4: ' + atom)
            for key in ('hypothesis_checks', 'excluded_claims'):
                require(isinstance(row[key], list) and row[key] and all(_text(item) for item in row[key]),
                        'missing completion ' + key)
            require(_text(row['next_action']), 'missing completion next action')
        else:
            require(weight == F(row['weight']) and row['status'] == state['status'] == 'partial'
                    and F(row['prior_grade']) == api['grade_of'](state) == F(1, 2)
                    and F(row['grade']) == F(3, 4) and api['on_main'](state, held)
                    and not any(k in state for k in api['GRADE_FIELDS']),
                    'decision must raise one nonempty reviewed default partial, unchanged weight: ' + atom)
        require(_text(row['grade_basis']) and _text(row['reviewer']) and _text(row['review_sections'])
                and family(row['reviewer']) == family(row['reviewer_family'])
                and family(row['reviewer_family']) != family(row['author_family']),
                'missing grade basis or cross-family scientific review: ' + atom)
        rname = row['review']
        rsrc = held[ids[rname]]
        receipt = row['review_receipt']
        require(rsrc['kind'] == 'scope_review' and ids[rname] not in old_ids
                and isinstance(receipt, dict) and set(receipt) == {'id', 'commit', 'url'}
                and type(receipt['id']) is int and receipt['id'] > 0
                and receipt['commit'] == rsrc['commit']
                and receipt['url'] == ('https://github.com/' + ledger['repository'] + '/pull/'
                                       + str(rsrc['pull_request']) + '#pullrequestreview-' + str(receipt['id'])),
                'missing new exact cross-family scope receipt: ' + atom)
        _unique(row['proofs'], 'duplicate proof references: ' + atom)
        require(row['proofs'] and isinstance(row['proof_sections'], dict)
                and set(row['proof_sections']) == set(row['proofs'])
                and all(_text(x) for x in row['proof_sections'].values())
                and all(held[ids[name]]['kind'] == 'proof_note' for name in row['proofs']),
                'missing direct proof or proof sections: ' + atom)
        if version == '1.31.0':
            authority = AUTH_131[atom]
            supplied = {ids[name]: (held[ids[name]]['blob_sha'], held[ids[name]]['pull_request'],
                                    row['proof_sections'][name]) for name in row['proofs']}
            require(supplied == authority['proofs'], 'Map 1.31 exact new proof set changed: ' + atom)
            require((ids[rname], rsrc['blob_sha'], rsrc['pull_request'], receipt['id'],
                     row['reviewer'], row['reviewer_family'], row['author_family'], row['review_sections'])
                    == authority['review'], 'Map 1.31 exact signed scope receipt changed: ' + atom)
        if version == '1.30.0':
            authority = AUTH_130[atom]
            supplied = {ids[name]: (held[ids[name]]['blob_sha'], held[ids[name]]['pull_request'],
                                    row['proof_sections'][name]) for name in row['proofs']}
            require(supplied == authority['proofs'], 'Map 1.30 exact new proof set changed: ' + atom)
            require((ids[rname], rsrc['blob_sha'], rsrc['pull_request'], receipt['id'],
                     row['reviewer'], row['reviewer_family'], row['author_family'], row['review_sections'])
                    == authority['review'], 'Map 1.30 exact signed scope receipt changed: ' + atom)
        if version == '1.29.0':
            supplied = {ids[name]: held[ids[name]]['blob_sha'] for name in row['proofs']}
            require(supplied == {F09_129_PROOF: '2e437203a27458bef6c1961dc0aa23c30f12e3b0'}
                    and F09_129_PROOF not in old_ids and held[F09_129_PROOF]['pull_request'] == 968,
                    'Map 1.29 requires the exact newly reviewed same-chirality surface proof')
            require(ids[rname] == F09_129_SCOPE and rsrc['blob_sha'] == '27782b13f59c21501a295e8473c0ea3b47afe4fe'
                    and rsrc['pull_request'] == 968 and receipt['id'] == 6517343812
                    and family(row['reviewer_family']) == 'anthropic' and family(row['author_family']) == 'openai'
                    and row['review_sections'].startswith('§1 PR 963:'),
                    'Map 1.29 requires the exact signed Claude F09 scope and recorded receipt')
        if version == '1.28.0':
            require(ids[rname] == SCHEDULE_128_REVIEW
                    and rsrc['blob_sha'] == '3d19e0b78335123c5b99584c9952d0ee784074d5'
                    and rsrc['pull_request'] == 945 and receipt['id'] == 6515970024
                    and family(row['reviewer_family']) == 'anthropic' and family(row['author_family']) == 'openai',
                    'Map 1.28 requires the exact joint cross-family scope receipt')
            required = {schedule_128_proof(name): SCHEDULE_128_BLOBS[name]
                        for name in SCHEDULE_128_REQUIRED[atom]}
            supplied = {ids[name]: held[ids[name]]['blob_sha'] for name in row['proofs']}
            require(supplied == required and set(required).isdisjoint(old_ids),
                    'Map 1.28 requires the exact globally new reviewed schedule proofs for ' + atom)
        if completion and version != '1.28.0':
            require(ids[rname] not in completion_reviews and receipt['id'] not in completion_receipts,
                    'completion requires a distinct scope receipt per atom')
            completion_reviews.add(ids[rname])
            completion_receipts.add(receipt['id'])
            if version == '1.24.0':
                supplied = {ids[name] for name in row['proofs']}
                prior_refs = {item['source'] for item in state['closure_evidence']}
                require(F10_REQUIRED_PROOFS <= supplied and F10_REQUIRED_PROOFS <= old_ids
                        and F10_REQUIRED_PROOFS.isdisjoint(prior_refs),
                        'Map 1.24 requires both exact new-to-F10 direct proof references')
            else:
                require(any(ids[name] not in old_ids for name in row['proofs']),
                        'completion requires a new direct proof')
        if version == '1.23.0':
            require(any(ids[name] not in old_ids for name in row['proofs']),
                    'Map 1.23 requires a new direct E13.2 proof')
        if version == '1.25.0':
            required_proof = '82e8d03d9615ad760c4da7bd52249b7753255c2b:n1/research/overlap_adjoint_20261205/overlap_field_equations_dec26.md'
            require(required_proof in {ids[name] for name in row['proofs']} and required_proof not in old_ids
                    and held[required_proof]['blob_sha'] == '03137729b0077af437f84542206828fbeeda1e5b',
                    'Map 1.25 requires the exact globally new direct E10.2 proof')
        if version == '1.26.0':
            # Provisional template: bind only after the corrected proof and
            # independent scope receipt are accepted on actual main.
            required_proof = 'be2ff5dd8e85d969dfbc1c4515bb3caec5cc2a75:n1/research/overlap_adjoint_20261205/overlap_complete_breaking_dec26.md'
            require(required_proof in {ids[name] for name in row['proofs']} and required_proof not in old_ids
                    and held[required_proof]['blob_sha'] == '5a929d45142dc5b2042a37236fb186f63c0bc7cb',
                    'Map 1.26 requires the exact globally new direct E08.2 proof')
        if version == '1.27.0':
            required_proof = '2e716081d464ba090563eb3f58d2389602e54cbc:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_dec26.md'
            require(required_proof in {ids[name] for name in row['proofs']} and required_proof not in old_ids
                    and held[required_proof]['blob_sha'] == '104952de812bf6e26c15c6c6e9cc9f2222f0ff49',
                    'Map 1.27 requires the exact globally new direct E15.2 proof')
            required_scope = '9d9fb2024cbf2871a7e2713158746772f06142cb:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_exact_audit_dec26.md'
            require(ids[rname] == required_scope and rsrc['blob_sha'] == '658bfd36cfc0953c232cd3e34042e20db7547cdf'
                    and rsrc['pull_request'] == 941 and receipt['id'] == 6515458380,
                    'Map 1.27 requires the exact E15.2 rational-certificate scope receipt')
        used.update((rname, *row['proofs']))

        def ref(name, sections, scope):
            return {'source': ids[name], 'sections': sections, 'scope': scope}

        scope = ref(rname, row['review_sections'], 'Independent cross-family grade scope review for ' + atom)
        closure = [ref(name, row['proof_sections'][name],
                       'Proof support within the independently reviewed ' + atom + ' scope only')
                   for name in row['proofs']] + [scope]
        for item in closure:
            if not any(existing['source'] == item['source'] for existing in state['closure_evidence']):
                state['closure_evidence'].append(item)
        if completion:
            for key in (*api['GRADE_FIELDS'], 'partial_status_review'):
                state.pop(key, None)
            state.update(status='complete', closure_note=row['grade_basis'],
                         completion_status_review=ids[rname], remaining_condition='',
                         **{key: copy.deepcopy(row[key]) for key in COMPLETION_KEYS})
        else:
            state.update(grade=F(3, 4), grade_basis=row['grade_basis'],
                         grade_review={'reviewer': row['reviewer'], 'reviewer_family': row['reviewer_family'],
                                       'author_family': row['author_family'], 'evidence': [scope]})
        revision['proof_decisions'].append(dict(route=route, atom=atom, weight=weight,
                                               prior_grade=F(row['prior_grade']), grade=F(row['grade']), scope_review=ids[rname],
                                               review_receipt=copy.deepcopy(receipt), status=row['status'], prior_status='partial'))
    require(used == set(ids), 'unapproved or unused source registration')
    changes = api['spin_grade_changes'](old, ledger)
    expected = {(row['route'], row['atom']): (row['status'], F(row['grade']), F(row['prior_grade']))
                for row in descriptor['decisions']}
    require(len(changes) == len(accepted) and {(x['route'], x['atom']) for x in changes} == accepted
            and all(x['previous_status'] == 'partial'
                    and (x['status'], x['grade'], x['previous_grade']) == expected[(x['route'], x['atom'])]
                    for x in changes), 'unexpected grade or status change')
    return descriptor, pin_api, root, old, old_assessment, ledger, changes


def _finish(api, prepared, candidate):
    descriptor, pins, root, old, before, ledger, changes = prepared
    if not candidate:
        accepted = pins['verify_review'](descriptor, root=root)
        pins['verify_programs'](descriptor, accepted, root=root)
        blobs = accepted['blobs']
        for name, document in (('ledger.json', ledger), ('assessment.json', api['assess'](ledger))):
            require(blobs['n1/milestones/' + name] == api['git_blob']((api['exact_json'](document) + '\n').encode()),
                    'implementation receipt reviewed another pending ' + name)
        ledger['scoring_revision'].update(review_status='accepted', distinct_code_review='accepted',
                                          implementation_review=copy.deepcopy(accepted['record']))
    return ledger


def replay(api, version=FIRST_VERSION, candidate=False, receipt=True):
    """Build pending stage, or bind the exact independently reviewed candidate.

    Candidate mode intentionally does not consume a published implementation
    receipt. Normal mode cannot bypass the real receipt even with receipt=False.
    """
    require(candidate or receipt, 'bare replay requires explicit local candidate mode')
    return _finish(api, _pending(api, version), candidate)


def _coverage(api, ledger, *, main_only):
    """Compute maximum atomic credit independently of the aggregate renderer."""
    held = {s['id']: s for s in ledger['evidence']}
    total = F(0)
    for m in ledger['milestones']:
        for part, weight in api['atomic_entries'](m):
            best = F(0)
            for route, state in part['routes'].items():
                allowed = api['on_main'] if route in ACTIVE else api['historical_on_main']
                if not main_only or allowed(state, held):
                    best = max(best, api['grade_of'](state))
            total += weight * best
    return total


def validate(api, ledger, candidate=False):
    """Strict deterministic equality and arithmetic/grade conservation."""
    try:
        version = ledger['map_version']
        prepared = _pending(api, version)
        descriptor, _, _, old, before, _, changes = prepared
        expected = _finish(api, prepared, candidate)
        require(api['exact_json'](ledger) == api['exact_json'](expected),
                'unexpected change to pinned grade-transition replay')
        after = api['assess_graded'](ledger)
        deltas = {r: F(0) for r in before['route_scores']}
        for x in changes:
            deltas[x['route']] += x['weight'] * (x['grade'] - x['previous_grade'])
        for route, gain in deltas.items():
            require(after['route_scores'][route] == before['route_scores'][route] + gain
                    and after['main_only_route_scores'][route] == before['main_only_route_scores'][route] + gain,
                    'unexpected route score or main-only movement: ' + route)
            completed_gain = sum((x['weight'] for x in changes
                                  if x['route'] == route and x['status'] == 'complete'), F(0))
            require(after['route_credit_breakdown'][route]['completed_weight']
                    == before['route_credit_breakdown'][route]['completed_weight'] + completed_gain,
                    'unexpected completed weight movement: ' + route)
            shifts = {key: 0 for key in before['grade_counts'][route]}
            for x in changes:
                if x['route'] == route:
                    shifts[str(x['previous_grade'])] -= 1
                    shifts[str(x['grade'])] += 1
            for key, expected_shift in shifts.items():
                require(after['grade_counts'][route][key] == before['grade_counts'][route][key] + expected_shift,
                        'unexpected route grade counts: ' + route)
        for main_only, key in ((False, 'cross_route_coverage'), (True, 'main_only_cross_route_coverage')):
            direct_old = _coverage(api, old, main_only=main_only)
            direct_new = _coverage(api, ledger, main_only=main_only)
            require(before[key] == direct_old and after[key] == direct_new
                    and F(0) <= direct_new - direct_old <= sum(deltas.values(), F(0)),
                    'wrong exact coverage increment: ' + key)
        expected_counts = {key: copy.deepcopy(before[key]) for key in ('status_counts', 'atomic_status_counts')}
        aggregate_ids = {m['id'] for m in old['milestones']}
        for x in changes:
            if x['status'] == 'complete':
                counts = expected_counts['atomic_status_counts']
                counts[x['route']]['partial'] -= 1
                counts[x['route']]['complete'] += 1
                # The original aggregate status of refined parents is frozen.
                if x['atom'] in aggregate_ids:
                    counts = expected_counts['status_counts']
                    counts[x['route']]['partial'] -= 1
                    counts[x['route']]['complete'] += 1
        explicit_shift = sum(-1 if x['status'] == 'complete' else 1 for x in changes)
        require(after['status_counts'] == expected_counts['status_counts']
                and after['atomic_status_counts'] == expected_counts['atomic_status_counts']
                and after['atomic_gate_count'] == before['atomic_gate_count'] == 103
                and after['milestone_count'] == before['milestone_count'] == 75
                and after['total_points'] == before['total_points'] == 100
                and after['explicit_grade_count'] == before['explicit_grade_count'] + explicit_shift,
                'status, budget, or fractional grade count changed')
        if version == '1.30.0':
            route = 'adjoint_overlap'
            require(deltas[route] == F(31,20)
                    and after['route_scores'][route] == after['main_only_route_scores'][route] == F(468,5)
                    and after['route_credit_breakdown'][route]['completed_weight'] == F(399,5)
                    and after['explicit_grade_count'] == 13
                    and after['grade_counts'][route] == {'0':0,'1':87,'3/4':13,'1/2':3,'1/4':0}
                    and all(deltas[r] == 0 for r in deltas if r != route),
                    'Map 1.30 unexpected authorized arithmetic')
        if version == '1.31.0':
            route = 'adjoint_overlap'
            require(deltas[route] == F(1)
                    and after['route_scores'][route] == after['main_only_route_scores'][route] == F(473,5)
                    and after['route_credit_breakdown'][route]['completed_weight'] == F(419,5)
                    and after['explicit_grade_count'] == 9
                    and after['grade_counts'][route] == {'0':0,'1':91,'3/4':9,'1/2':3,'1/4':0}
                    and all(deltas[r] == 0 for r in deltas if r != route),
                    'Map 1.31 unexpected authorized arithmetic')
        require(after['assessment_state'] == ('proposed' if candidate else 'reviewed'),
                'candidate/publication state mismatch')
        return []
    except (KeyError, OSError, AttributeError, ValueError, TypeError, IndexError, StopIteration,
            ZeroDivisionError) as exc:
        return ['grade transition: ' + str(exc)]
