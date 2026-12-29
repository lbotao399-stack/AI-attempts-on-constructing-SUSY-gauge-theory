"""Exact and adversarial regressions for the authorized incremental grade stage.

The normal CI path requires the real reviewed publication. The explicit
--candidate switch exists solely for pre-review local testing. All mutations
take place in an isolated fixture, never in the repository being reviewed.
"""
from __future__ import annotations

from contextlib import contextmanager
import copy
from fractions import Fraction as F
import importlib.util
import json
import os
import subprocess
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Independent publication-stage authorization. Keep this small stage table
# distinct from the proposal being tested; an edited proposal cannot select
# its own approved atom/weight set or expected score. Historical versions keep
# their exact old tests in their pinned archive.
APPROVED_STAGES = {
    "1.15.0": {
        "predecessor": "1.14.0",
        "prior_ledger_blob": "6293dd4584f7315c489bdeee0f7e748816e09d97",
        "prior_assessment_blob": "c3e7f80902b5248fe30d30ca3159b1598a053604",
        "prior_test_blob": "03f01c3a2fec529dda8a305bea0f0e10a83f4a33",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("E12.2", "adjoint_overlap"): F(8, 5),
                      ("E16.2", "adjoint_overlap"): F(4, 5)},
        "held": {"D06.2", "E13.2", "E14.2", "E15.2"},
        "prior_grades": {("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("81.45"),
        "score": F("82.05"),
        "completed": F("59.40"),
        "explicit_grades": 9,
    },
    "1.16.0": {
        "predecessor": "1.15.0",
        "prior_ledger_blob": "c7ecfd9afaa3749409a5cfd63320bac600d12b99",
        "prior_assessment_blob": "62df68dc83e09626ddfe272ce9e34c88518d7bf3",
        "prior_test_blob": "9d014ec9d2b62b1cda64a529af32aa049ffbbbb4",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("D08", "adjoint_overlap"): F(2),
                      ("D12", "adjoint_overlap"): F(1),
                      ("F04", "adjoint_overlap"): F(1),
                      ("F08", "adjoint_overlap"): F(2),
                      ("F09", "adjoint_overlap"): F(2),
                      ("F10", "adjoint_overlap"): F(2)},
        "held": {"F05", "F02", "E14.2"},
        "prior_grades": {("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("82.05"),
        "score": F("84.55"),
        "completed": F("59.40"),
        "explicit_grades": 15,
    },
    "1.17.0": {
        "predecessor": "1.16.0",
        "prior_ledger_blob": "11c933224bc82042099418265d5f17d857d57f10",
        "prior_assessment_blob": "5218ad8371ebbc12aca5bcf3440263c02025b0b6",
        "prior_test_blob": "e4858c7b201fdc6604ae1a77587e663da18e2e05",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("D06.2", "adjoint_overlap"): F(4, 5),
                      ("F07", "adjoint_overlap"): F(1)},
        "held": {"D08", "F02", "F05", "E14.2"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("84.55"),
        "score": F("85.00"),
        "completed": F("59.40"),
        "explicit_grades": 17,
    },
    "1.18.0": {
        "predecessor": "1.17.0",
        "prior_ledger_blob": "c4e4c675356ec0a8ac66b9753cc2eb45c24a7894",
        "prior_assessment_blob": "52227b7fc269a0e10e374a08cd268fbb7b9d218f",
        "prior_test_blob": "99b00dae6513dccde480028a15e3d1e2e8346e08",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("D09", "adjoint_overlap"): F(2),
                      ("F03", "adjoint_overlap"): F(1),
                      ("F05", "adjoint_overlap"): F(2),
                      ("F06", "adjoint_overlap"): F(1)},
        "held": {"F02", "D08", "E14.2", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("E14.2", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("85.00"),
        "score": F("86.50"),
        "completed": F("59.40"),
        "explicit_grades": 21,
    },
    "1.19.0": {
        "predecessor": "1.18.0",
        "prior_ledger_blob": "08b07de4a15a97231bce2f724219597b2faec849",
        "prior_assessment_blob": "cf6025cfa9d5dc6830537f111e74f2404b34fc08",
        "prior_test_blob": "8bfb15dc8123b03ce373b24c02a2c32e784104c7",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F02", "adjoint_overlap"): F(2)},
        "held": {"D08", "D09", "D11", "D12", "F03", "F05", "F06", "F08", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("D09", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F03", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F08", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("86.50"),
        "score": F("87.00"),
        "completed": F("59.40"),
        "explicit_grades": 22,
    },
    "1.20.0": {
        "predecessor": "1.19.0",
        "prior_ledger_blob": "6e9ff5dd26a59322efdf35b0c972bca5fb08ff75",
        "prior_assessment_blob": "520d5ac1df134026eddd19f3295979ec93ca3613",
        "prior_test_blob": "c05a62b9cca66f56e1b5d431a07cc63c4972d9a8",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F02", "adjoint_overlap"): F(2)},
        "held": {"D08", "D09", "D10.2", "D11", "D12", "F01", "F03", "F04", "F05", "F06", "F08", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("D09", "adjoint_overlap"): F(3, 4),
                         ("D10.2", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F01", "adjoint_overlap"): F(3, 4),
                         ("F04", "adjoint_overlap"): F(3, 4),
                         ("F03", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F08", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("87.00"),
        "score": F("87.50"),
        "completed": F("61.40"),
        "explicit_grades": 21,
    },
    "1.21.0": {
        "predecessor": "1.20.0",
        "prior_ledger_blob": "e11970a29f215e759cd15e662a5f3bbe97c83e6c",
        "prior_assessment_blob": "9e565e391bf2604f638fb94b160e772398d69321",
        "prior_test_blob": "2fa2974fcbe0810460874785c7b4d4c13dd32f5c",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F04", "adjoint_overlap"): F(1),
                      ("F08", "adjoint_overlap"): F(2)},
        # Held obligations from the published F04 and F08 scope receipts.
        "held": {"D08", "D09", "D10.2", "D11", "D12", "F01", "F03", "F05", "F06", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("D09", "adjoint_overlap"): F(3, 4),
                         ("D10.2", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F01", "adjoint_overlap"): F(3, 4),
                         ("F03", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("87.50"),
        "score": F("88.25"),
        "completed": F("64.40"),
        "explicit_grades": 19,
    },
    "1.22.0": {
        "predecessor": "1.21.0",
        "prior_ledger_blob": "b70e7bfabc029ac08e2d714367cb3a54e6a2d66b",
        "prior_assessment_blob": "b8bee506e5d5b7706091acf264d8c6217a7de1b9",
        "prior_test_blob": "b362a3152e9f2a6e3975980c429cd04685f6c546",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F03", "adjoint_overlap"): F(1),
                      ("F07", "adjoint_overlap"): F(1)},
        # Held obligations from the published F03 and F07 scope receipts.
        "held": {"D08", "D09", "D10.2", "D11", "D12", "F01", "F05", "F06", "F10"},
        "prior_grades": {("D08", "adjoint_overlap"): F(3, 4),
                         ("D09", "adjoint_overlap"): F(3, 4),
                         ("D10.2", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F01", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F10", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("88.25"),
        "score": F("88.75"),
        "completed": F("66.40"),
        "explicit_grades": 17,
    },
    "1.23.0": {
        "predecessor": "1.22.0",
        "prior_ledger_blob": "189b980d1e5c9f96d3f74392ed6d6b523922d97f",
        "prior_assessment_blob": "838fbd7eec04ffe21d7db50f0dfe71440a88dc20",
        "prior_test_blob": "13e01ba5a4c8e7b0ef9f9e8e736f021620e236a3",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("E13.2", "adjoint_overlap"): F(8, 5)},
        "held": {"D10.2", "D11", "E12.2", "E14.2", "E15.2", "E16.2"},
        "prior_grades": {("D10.2", "adjoint_overlap"): F(3, 4),
                         ("E12.2", "adjoint_overlap"): F(3, 4),
                         ("E14.2", "adjoint_overlap"): F(3, 4),
                         ("E15.2", "adjoint_overlap"): F(1, 2),
                         ("E16.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("88.75"),
        "score": F("89.15"),
        "completed": F("66.40"),
        "explicit_grades": 18,
    },
    "1.24.0": {
        "predecessor": "1.23.0",
        "prior_ledger_blob": "54e9c569e76cf0396e9f91a7438a0ceeb911b7b5",
        "prior_assessment_blob": "e1faee566e8826e6f3d628888ae2edc9a85086c0",
        "prior_test_blob": "6b1545d99f399360e378e24c8e89ee4ac321d798",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("F10", "adjoint_overlap"): F(2)},
        "held": {"D10.2", "D11", "D12", "E14.2", "F01", "F05", "F06", "F09"},
        "prior_grades": {("D10.2", "adjoint_overlap"): F(3, 4),
                         ("D12", "adjoint_overlap"): F(3, 4),
                         ("F01", "adjoint_overlap"): F(3, 4),
                         ("F05", "adjoint_overlap"): F(3, 4),
                         ("F06", "adjoint_overlap"): F(3, 4),
                         ("F09", "adjoint_overlap"): F(3, 4),
                         ("E14.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("89.15"),
        "score": F("89.65"),
        "completed": F("68.40"),
        "explicit_grades": 17,
    },
    "1.25.0": {
        "predecessor": "1.24.0",
        "prior_ledger_blob": "69fc4c9f1c544b16420581aa69986742cd1c1d4a",
        "prior_assessment_blob": "477d96862224cca78b48ef06e475e85670ced259",
        "prior_test_blob": "b408c930ad321fcfc4f5d6af70c742b3dde54ba4",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("E10.2", "adjoint_overlap"): F(4, 5)},
        "held": {"D11", "E07.2", "E08.2", "E12.2"},
        "prior_grades": {("E12.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("89.65"),
        "score": F("89.85"),
        "completed": F("68.40"),
        "explicit_grades": 18,
    },
    "1.26.0": {
        "predecessor": "1.25.0",
        "prior_ledger_blob": "2049c9b6c76a5a87be513ace38f3a580e401f098",
        "prior_assessment_blob": "5ee30729844a8545df509fb9b5a1537a6767edee",
        "prior_test_blob": "5113e281c73ba6f78043f712c40f6ba2bc48dfbc",
        "prior_workflow_blob": "be9bbbcbb9d52ce269ed1daf48d282a0f0e56d52",
        "decisions": {("E08.2", "adjoint_overlap"): F(8, 5)},
        "held": {"D11", "E07.2", "E10.2", "E12.2"},  # Provisional; bind exact scope.
        "prior_grades": {("E10.2", "adjoint_overlap"): F(3, 4),
                         ("E12.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("89.85"),
        "score": F("90.25"),
        "completed": F("68.40"),
        "explicit_grades": 19,
    },
    "1.27.0": {
        "predecessor": "1.26.0",
        "prior_ledger_blob": "9a6564a260211d363b914a1170a5fb5cdea59d2a",
        "prior_assessment_blob": "6cf6871d8b99b036199e6c60b85b157b814f0614",
        "prior_test_blob": "56a815fe3caebc24b0d35218cf606e1a913ea278",
        "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
        "decisions": {("E15.2", "adjoint_overlap"): F(4, 5)},
        "held": {"D11", "E07.2", "E12.2", "E13.2", "E16.2"},
        "prior_grades": {("E12.2", "adjoint_overlap"): F(3, 4),
                         ("E13.2", "adjoint_overlap"): F(3, 4),
                         ("E16.2", "adjoint_overlap"): F(3, 4)},
        "prior_score": F("90.25"),
        "score": F("90.45"),
        "completed": F("68.40"),
        "explicit_grades": 20,
    },
    "1.29.0": {
        "predecessor": "1.28.0",
        "prior_ledger_blob": "f62b86fb4343c62c5755b08a98afeb419fa76ff0",
        "prior_assessment_blob": "733761430296021087b3c5cf2e2e1e5ee4bc9a80",
        "prior_test_blob": "78208a31c85b6aabb7174d675bf8713af0dfb165",
        "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
        "decisions": {("F09", "adjoint_overlap"): F(2)},
        "held": set(["D06.2","D09","D11","E07.2","E11","E12.2","E13.2","E14.2","E15.2","E16.2","F01","F05","F06"]),
        "prior_grades": {(atom, "adjoint_overlap"): F(3,4) for atom in
                         ["D06.2","D09","E11","E12.2","E13.2","E14.2","E15.2","E16.2","F01","F05","F06"]},
        "prior_score": F("91.55"),
        "score": F("92.05"),
        "completed": F("73.60"),
        "explicit_grades": 17,
    },
    "1.28.0": {
        "predecessor": "1.27.0",
        "prior_ledger_blob": "bea110ff792725454c367d8e71704d9fdb6d708b",
        "prior_assessment_blob": "850f225b2012e8ca583a7bcefee7c9e24a77392e",
        "prior_test_blob": "d895ffbaa4cff6dd304431841b62fa9307c7a598",
        "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
        "decisions": {("D03.2.2", "adjoint_overlap"): F(6, 5),
                      ("D04.2", "adjoint_overlap"): F(4, 5),
                      ("D07.2", "adjoint_overlap"): F(4, 5),
                      ("D10.2", "adjoint_overlap"): F(8, 5)},
        "held": {"D11", "E07.2", "E11", "E12.2", "E13.2", "E14.2", "E15.2", "E16.2"},
        "prior_grades": {(atom, "adjoint_overlap"): F(3, 4) for atom in
                         ("E11", "E12.2", "E13.2", "E14.2", "E15.2", "E16.2")},
        "prior_score": F("90.45"),
        "score": F("91.55"),
        "completed": F("71.60"),
        "explicit_grades": 18,
    },
}
# UNPUBLISHED SKELETON. Populate these from actual merged predecessor bytes
# only after the independent scientific scope/receipt set is authorized.
STAGE130_ARCHIVE = {'prior_ledger_blob': '4ede19730dd6a0894223a3b287d267b4ebf0a629', 'prior_assessment_blob': '4fb33e87d565642e7558819f250d1a14d1455f98', 'prior_test_blob': '8e275354ac0c75c49c3c6e8be53b6359daa2d913', 'prior_workflow_blob': '7e46969d3ee0e54d4666bfaff6f291ee6de811f7'}
if STAGE130_ARCHIVE is not None:
    APPROVED_STAGES["1.30.0"] = {
        "predecessor": "1.29.0",
        **STAGE130_ARCHIVE,
        "decisions": {(a, "adjoint_overlap"): F(w) for a,w in (
            ("D03.2.2", "6/5"), ("D09", "2"), ("F01", "1"), ("F05", "2"))},
        "held": {"D01.2", "D06.2", "D08", "D11", "D12", "E07.2", "E08.2", "E09", "E10.2", "E11",
                 "E12.2", "E13.2", "E14.2", "E15.2", "E16.2", "F06"},
        "prior_grades": {(a, "adjoint_overlap"): F(3,4) for a in (
            "D06.2", "D08", "D12", "E08.2", "E09", "E10.2", "E11", "E12.2", "E13.2", "E14.2", "E15.2", "E16.2", "F06")},
        "prior_score": F("92.05"), "score": F("93.60"),
        "completed": F("79.80"), "explicit_grades": 13,
    }
STAGE131_ARCHIVE = {'prior_ledger_blob': '8a9b8d053ca4afc1571e387e73ef7edc47c66a71', 'prior_assessment_blob': 'b654950eef256a6a5ca2d2c934e6048d32caf327', 'prior_test_blob': '5cf51b452ada943a4e3035006639f54e32730970', 'prior_workflow_blob': '7e46969d3ee0e54d4666bfaff6f291ee6de811f7'}
# Fail closed while D12 exact proof/receipt and source_main are pending.
STAGE131_AUTHORIZED = True
if STAGE131_AUTHORIZED:
    APPROVED_STAGES["1.31.0"] = {
        "predecessor": "1.30.0", **STAGE131_ARCHIVE,
        "decisions": {(a, "adjoint_overlap"): F(1) for a in ("D12", "E09", "E11", "F06")},
        "held": {"D01.2","D06.2","D08","D11","E07.2","E08.2","E10.2","E12.2","E13.2","E14.2","E15.2","E16.2"},
        "prior_grades": {(a, "adjoint_overlap"): F(3,4) for a in (
            "D06.2","D08","E08.2","E10.2","E12.2","E13.2","E14.2","E15.2","E16.2")},
        "prior_score": F("93.60"), "score": F("94.60"),
        "completed": F("83.80"), "explicit_grades": 9,
    }
STAGE132_ARCHIVE = {'prior_ledger_blob': '5dd20902c7b63ee7108ed39056f3f30b496702a9', 'prior_assessment_blob': 'fff8172ba43a738c3704b2551c4e654a49727b62', 'prior_test_blob': 'f5b44b692b32e3b97e6e242ae26b858e65a8d1fc', 'prior_workflow_blob': '7e46969d3ee0e54d4666bfaff6f291ee6de811f7'}
STAGE132_AUTHORIZED = True
if STAGE132_AUTHORIZED:
    APPROVED_STAGES["1.32.0"] = {
        "predecessor": "1.31.0", **STAGE132_ARCHIVE,
        "decisions": {("D06.2","adjoint_overlap"): F(4,5), ("D11","adjoint_overlap"): F(2), ("D08","adjoint_overlap"): F(2)},
        "held": {"D01.2","E07.2","E08.2","E10.2","E12.2","E13.2","E14.2","E15.2","E16.2"},
        "prior_grades": {(a,"adjoint_overlap"): F(3,4) for a in ("E08.2","E10.2","E12.2","E13.2","E14.2","E15.2","E16.2")},
        "prior_score": F("94.60"), "score": F("96.30"), "completed": F("88.60"), "explicit_grades": 7,
    }
APPROVED_STAGES["1.33.0"] = {
    "predecessor":"1.32.0", **{'prior_ledger_blob': '79326c782dd6c06be421377847be178271a62e8c', 'prior_assessment_blob': '1f46abdeae9e0eb8fcb9ff2b4f8ec845a9cc13d0', 'prior_test_blob': '663203085c345f398a2e9005e91f61091a615921', 'prior_workflow_blob': '7e46969d3ee0e54d4666bfaff6f291ee6de811f7'},
    "decisions":{("E14.2","adjoint_overlap"): F(4,5)},
    "held":set(['D01.2', 'E07.2', 'E08.2', 'E10.2', 'E12.2', 'E13.2', 'E15.2', 'E16.2']),
    "prior_grades":{(a,"adjoint_overlap"):F(3,4) for a in ("E08.2","E10.2","E12.2","E13.2","E15.2","E16.2")},
    "prior_score":F("96.30"),"score":F("96.50"),"completed":F("89.40"),"explicit_grades":6,
}
APPROVED_STAGES["1.34.0"] = {
    "predecessor":"1.33.0", **{'prior_ledger_blob': '79f2a539086d250254d1390f50bc3dc99d0d5149', 'prior_assessment_blob': 'dae977c206ef40d8e935166c2f083cc40917255a', 'prior_test_blob': '0462f69b4deb312f20f12427dafa83ee1c9e4ef6', 'prior_workflow_blob': '7e46969d3ee0e54d4666bfaff6f291ee6de811f7'},
    "decisions":{("E13.2","adjoint_overlap"): F(8,5)},
    "held":set(['D01.2', 'E07.2', 'E08.2', 'E10.2', 'E12.2', 'E15.2', 'E16.2']),
    "prior_grades":{(a,"adjoint_overlap"):F(3,4) for a in ("E08.2","E10.2","E12.2","E15.2","E16.2")},
    "prior_score":F("96.50"),"score":F("96.90"),"completed":F("91.00"),"explicit_grades":5,
}
APPROVED_STAGES['1.35.0'] = {'predecessor': '1.34.0', 'prior_ledger_blob': '8fbec700aa52d0577beda717670de3bf9ebd3e2b', 'prior_assessment_blob': '817d77ce4af5da8e00a6244240393eb4461c7be3', 'prior_test_blob': 'de194c864d89296d32072cfa520dc023460e33fa', 'prior_workflow_blob': '7e46969d3ee0e54d4666bfaff6f291ee6de811f7'} | {
 'decisions':{('E07.2','adjoint_overlap'): F(9,5),('E15.2','adjoint_overlap'): F(4,5),('E16.2','adjoint_overlap'):F(4,5)},
 'held':{'D01.2','E08.2','E10.2','E12.2'},
 'prior_grades':{(a,'adjoint_overlap'):F(3,4) for a in ('E08.2','E10.2','E12.2','E15.2','E16.2')},
 'prior_score':F('96.90'),'score':F('97.75'),'completed':F('92.60'),'explicit_grades':4,
}
APPROVED_STAGES["1.36.0"] = {
    "predecessor": "1.35.0", "prior_ledger_blob": "a153a8402ec12376b1d7a91bffa40a8e2e0154c2",
    "prior_assessment_blob": "aa7455530b486e0cf62566c908dddc4699cd3b34",
    "prior_test_blob": "f353e5c9b40b7de0992f51b763a64d87ca8be969",
    "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
    "decisions": {("D01.2", "adjoint_overlap"): F(8, 5)},
    "held": {"E07.2", "E08.2", "E10.2", "E12.2"},
    "prior_grades": {(a, "adjoint_overlap"): F(3, 4) for a in ("E07.2", "E08.2", "E10.2", "E12.2")},
    "prior_score": F("97.75"), "score": F("98.15"), "completed": F("92.60"), "explicit_grades": 5,
}
APPROVED_STAGES["1.37.0"] = {
    "predecessor": "1.36.0", "prior_ledger_blob": "f62c3c7925b783f643b7a0ab94b7e564773772ad",
    "prior_assessment_blob": "8bc038ff4b5b3152e7cdd2a6a1390b6db8f379ac",
    "prior_test_blob": "3b01f164cb7c0d916aa635a157a77fa38a1bcd46",
    "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
    "decisions": {("E08.2", "adjoint_overlap"): F(8,5), ("E10.2", "adjoint_overlap"): F(4,5)},
    "held": {"D01.2", "E07.2", "E12.2"},
    "prior_grades": {(a,"adjoint_overlap"): F(3,4) for a in ("D01.2","E07.2","E08.2","E10.2","E12.2")},
    "prior_score": F("98.15"), "score": F("98.75"), "completed": F(95), "explicit_grades": 3,
}
APPROVED_STAGES["1.38.0"] = {
    "predecessor": "1.37.0", "prior_ledger_blob": "d4bda0040319c40d4f67cbf44a6a71b311e8eaf1",
    "prior_assessment_blob": "22d5516c53be135d82e232b6aa7efa999776608b",
    "prior_test_blob": "c0a61cea8052e7ba72cfa06076a8a257dd58b79f",
    "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
    "decisions": {("E12.2","adjoint_overlap"): F(8,5)},
    "held": {"D01.2","E07.2"},
    "prior_grades": {(a,"adjoint_overlap"): F(3,4) for a in ("D01.2","E07.2","E12.2")},
    "prior_score": F("98.75"), "score": F("99.15"), "completed": F("96.60"), "explicit_grades": 2,
}
APPROVED_STAGES["1.39.0"] = {
    "predecessor": "1.38.0", "prior_ledger_blob": "8663cc68e6dff3d4524954ac37a21ebeaf2c513e",
    "prior_assessment_blob": "13824476ccff29685aeadd080595466c2540d603",
    "prior_test_blob": "7fd1fc3b078408cd37c6fc7c72d8bb601d17d015",
    "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
    "decisions": {("E07.2","adjoint_overlap"): F(9,5)},
    "held": {"D01.2"},
    "prior_grades": {(a,"adjoint_overlap"): F(3,4) for a in ("D01.2","E07.2")},
    "prior_score": F("99.15"), "score": F("99.60"), "completed": F("98.40"), "explicit_grades": 1,
}
APPROVED_STAGES["1.40.0"] = {
    "predecessor": "1.39.0", "prior_ledger_blob": "ca2b8665d2561d21ce2a915b632baa889ed3c448",
    "prior_assessment_blob": "7c3879ea59a07063b546d25ba2bd7e2606df5d0c",
    "prior_test_blob": "397d2130eca1a83e7b37a0a49916676846e13f48",
    "prior_workflow_blob": "7e46969d3ee0e54d4666bfaff6f291ee6de811f7",
    "decisions": {("D01.2","adjoint_overlap"): F(8,5)},
    "held": set(),
    "prior_grades": {("D01.2","adjoint_overlap"): F(3,4)},
    "prior_score": F("99.60"), "score": F("100"), "completed": F("100"), "explicit_grades": 0,
}
CANDIDATE = "--candidate" in sys.argv
if CANDIDATE:
    sys.argv.remove("--candidate")
if "--version" in sys.argv:
    i = sys.argv.index("--version")
    VERSION = sys.argv[i + 1]
    del sys.argv[i:i + 2]
else:
    # Before review the live ledger may still be the frozen predecessor. CI
    # without --candidate must dispatch from the actual reviewed live ledger.
    VERSION = (max(APPROVED_STAGES, key=lambda v: tuple(map(int, v.split("."))))
               if CANDIDATE else json.loads((HERE / "ledger.json").read_bytes())["map_version"])
assert VERSION in APPROVED_STAGES, "unauthorized incremental regression stage"
APPROVED = APPROVED_STAGES[VERSION]
COMPLETION = VERSION in ("1.20.0", "1.21.0", "1.22.0", "1.24.0", "1.29.0", "1.30.0", "1.31.0", "1.32.0", "1.33.0", "1.34.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0")
MIXED = VERSION == "1.28.0"
PREDECESSOR = APPROVED["predecessor"]
ROUTE = "adjoint_overlap"
ATOM = next(atom for atom, route in APPROVED["decisions"] if route == ROUTE)
DUAL_COMPLETION = VERSION in ("1.21.0", "1.22.0")
SECOND_ATOM = list(APPROVED["decisions"])[1][0] if DUAL_COMPLETION else None
# The held-atom mutation must actually change a default-half grade;
# a previously reviewed 3/4 hold would make that test a no-op.
if VERSION == "1.40.0":
    # No held leaf remains. An already complete unapproved atom provides a genuine mutation.
    HELD_ATOM = "E07.2"
elif VERSION in {"1.24.0", "1.36.0", "1.37.0", "1.38.0", "1.39.0"}:
    # The exact F10 and D01.2 scope may list only already-reviewed partial holds.
    HELD_ATOM = next((atom for atom in sorted(APPROVED["held"])
                      if APPROVED["prior_grades"].get((atom, ROUTE), F(1, 2)) == F(1, 2)),
                     min(APPROVED["held"]))
else:
    HELD_ATOM = next(atom for atom in sorted(APPROVED["held"])
                     if (atom, ROUTE) not in APPROVED["prior_grades"])
HELD_MUTATION_GRADE = F(1, 2) if (VERSION in {"1.24.0", "1.36.0", "1.37.0", "1.38.0", "1.39.0"} and
    APPROVED["prior_grades"].get((HELD_ATOM, ROUTE)) == F(3, 4)) else F(3, 4)
DELTA = sum((w / 4 for w in APPROVED["decisions"].values()), F(0)) + (F(1,2) if VERSION == "1.32.0" else F(0))
COMPLETE_ATOMS = ({("E15.2", ROUTE), ("E16.2", ROUTE)} if VERSION=="1.35.0" else set(APPROVED["decisions"]) if COMPLETION else
                  {("D04.2", ROUTE), ("D07.2", ROUTE), ("D10.2", ROUTE)} if MIXED else set())
COMPLETE_DELTA = sum((APPROVED["decisions"][key] for key in COMPLETE_ATOMS), F(0))
SCOPE_DELTA = F(0) if VERSION == "1.32.0" else DELTA - COMPLETE_DELTA / 4
FORGED_REVIEWER = ("OpenAI Codex GPT-6 /root/forged_reviewer" if MIXED or VERSION in {"1.29.0", "1.32.0", "1.33.0", "1.34.0", "1.35.0", "1.36.0"}
                   else "Anthropic Claude Opus 5.6 /root/forged_reviewer")
FORGED_FAMILY = "OpenAI GPT-6" if MIXED or VERSION in {"1.29.0", "1.32.0", "1.33.0", "1.34.0", "1.35.0", "1.36.0"} else "Claude Opus 6"
STEM = "map_" + VERSION.replace(".", "_")
PRIOR_STEM = "map_" + PREDECESSOR.replace(".", "_")
PLAN = "n1/milestones/grade_transitions/" + STEM + ".json"
SOURCES = "n1/milestones/grade_transitions/" + STEM + "_sources.json"
RECEIPT = "n1/milestones/grade_transitions/" + STEM + "_receipt.json"
REVIEW_PIN = "n1/milestones/grade_transitions/" + STEM + "_implementation_pin.json"

def read(path):
    return json.loads(path.read_bytes(), parse_float=F)


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


manager = load("incremental_milestones", HERE / "manage.py")
coord = load("incremental_independent_coordination", ROOT / "coordination/manage.py")
engine = runpy.run_path(str(HERE / "grade_transition.py"))
pin_api = runpy.run_path(str(HERE / "grade_transition_pin.py"))
history = runpy.run_path(str(HERE / "replay_grade_history.py"))


def leaf_records(ledger):
    return {node["id"]: (node, weight) for item in ledger["milestones"]
            for node, weight in manager.atomic_entries(item)}


def link_with_copies(src: Path, dst: Path, copy_paths):
    """Mount read-only source inputs except the small files to be tampered."""
    dst.mkdir(parents=True, exist_ok=True)
    grouped = {}
    for path in copy_paths:
        parts = tuple(path.parts)
        grouped.setdefault(parts[0], []).append(Path(*parts[1:]))
    for entry in src.iterdir():
        target = dst / entry.name
        if entry.name not in grouped:
            target.symlink_to(entry, target_is_directory=entry.is_dir())
        elif entry.is_dir():
            link_with_copies(entry, target, grouped[entry.name])
        else:
            shutil.copy2(entry, target)


@contextmanager
def altered(path, replacement):
    old = path.read_bytes()
    assert not path.is_symlink()
    path.write_bytes(replacement)
    try:
        yield
    finally:
        path.write_bytes(old)


@contextmanager
def absent(path):
    assert not path.is_symlink()
    if not path.exists():
        yield
        return
    replacement = path.with_name(path.name + ".fixture-removed")
    path.rename(replacement)
    try:
        yield
    finally:
        replacement.rename(path)


class IncrementalGradeTransition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = engine["plan"](vars(manager), VERSION)
        cls.before = engine["baseline"](vars(manager), "ledger.json", VERSION)
        cls.before_assessment = engine["baseline"](vars(manager), "assessment.json", VERSION)
        cls.pending = engine["replay"](vars(manager), VERSION, candidate=True)
        cls.pending_assessment = manager.assess(cls.pending)

        cls.temporary = tempfile.TemporaryDirectory(prefix="grade-transition-tests-")
        cls.addClassCleanup(cls.temporary.cleanup)
        cls.fixture = Path(cls.temporary.name)
        shutil.copytree(HERE, cls.fixture / "n1/milestones")
        shutil.copytree(ROOT / "coordination", cls.fixture / "coordination")
        shutil.copytree(ROOT / ".github", cls.fixture / ".github")
        shutil.copy2(ROOT / "COORDINATION.md", cls.fixture / "COORDINATION.md")
        for item in ROOT.iterdir():
            if item.name not in {".git", ".github", "n1", "coordination", "COORDINATION.md"}:
                (cls.fixture / item.name).symlink_to(item, target_is_directory=item.is_dir())
        for item in (ROOT / "n1").iterdir():
            if item.name not in {"research", "milestones"}:
                (cls.fixture / "n1" / item.name).symlink_to(item, target_is_directory=item.is_dir())
        # The stage provenance verifier requires actual regular byte-exact files
        # for the newly reviewed sources (rather than symlinks).
        copy_sources = [Path(s["path"]).relative_to("n1/research")
                        for s in cls.plan["sources"].values()]
        link_with_copies(ROOT / "n1/research", cls.fixture / "n1/research", copy_sources)

        old_project = engine["baseline"](vars(manager), "project.json", VERSION)
        assessment_bytes = (manager.exact_json(cls.pending_assessment) + "\n").encode()
        cls.pending_project = copy.deepcopy(old_project)
        main = cls.plan["source_main"]["commit"]
        cls.pending_project.update(observed_main=main, snapshot_date=cls.plan["date"])
        cls.pending_project["milestone_source"] = dict(
            commit="0" * 40, branch="dot/map-" + VERSION.rsplit(".", 1)[0].replace(".", "-") + "-grade-transition", pull_request=0,
            assessment_path="n1/milestones/assessment.json",
            assessment_blob=manager.git_blob(assessment_bytes), assessed_main=main,
            proof_commit=main, pending_pins=["commit", "pull_request"],
        )

    @contextmanager
    def fixture_modules(self, *, pending=False):
        with patch.object(manager, "HERE", self.fixture / "n1/milestones"), \
                patch.object(coord, "ROOT", self.fixture):
            if pending:
                # These copies are read by the independent coordinator.
                ledger_path = self.fixture / "n1/milestones/ledger.json"
                data = (manager.exact_json(self.pending) + "\n").encode()
                with altered(ledger_path, data):
                    yield
            else:
                yield

    @contextmanager
    def changed_plan(self, edit):
        plan = copy.deepcopy(self.plan)
        edit(plan)
        with altered(self.fixture / PLAN, (json.dumps(plan, ensure_ascii=False, indent=2) + "\n").encode()):
            yield plan

    @contextmanager
    def alternate_125_proof_origin(self):
        """An authenticated globally-new proof ID is not necessarily authorized."""
        required = "overlap_field_equations_dec26.md"
        proof = self.plan["sources"][required]
        scope = self.plan["sources"][self.plan["decisions"][0]["review"]]
        alternate = scope["commit"] + ":" + proof["path"]
        self.assertNotIn(alternate, {x["id"] for x in self.before["evidence"]})
        self.assertNotEqual(alternate, proof["id"])
        # The later integration commit really contains both source files. Use its
        # existing exact origin certificate instead of forging any Git objects.
        source_pin = self.fixture / SOURCES
        replacement_pin = read(source_pin)
        self.assertIn(scope["commit"], replacement_pin["origins"])
        del replacement_pin["origins"][proof["commit"]]

        def replace_origin(descriptor):
            record = descriptor["sources"][required]
            record["commit"] = scope["commit"]
            record["id"] = alternate
            record["url"] = record["url"].replace(proof["commit"], scope["commit"])

        with self.changed_plan(replace_origin) as descriptor, \
                altered(source_pin, json.dumps(replacement_pin).encode()):
            self.assertTrue(pin_api["verify_sources"](descriptor, root=self.fixture))
            yield

    @contextmanager
    def alternate_126_proof_origin(self):
        """An authenticated globally-new proof ID is not necessarily authorized."""
        required = "overlap_complete_breaking_dec26.md"
        proof = self.plan["sources"][required]
        scope = self.plan["sources"][self.plan["decisions"][0]["review"]]
        alternate = scope["commit"] + ":" + proof["path"]
        self.assertNotIn(alternate, {x["id"] for x in self.before["evidence"]})
        self.assertNotEqual(alternate, proof["id"])
        # The later integration commit really contains both source files. Use its
        # existing exact origin certificate instead of forging any Git objects.
        source_pin = self.fixture / SOURCES
        replacement_pin = read(source_pin)
        self.assertIn(scope["commit"], replacement_pin["origins"])
        del replacement_pin["origins"][proof["commit"]]

        def replace_origin(descriptor):
            record = descriptor["sources"][required]
            record["commit"] = scope["commit"]
            record["id"] = alternate
            record["url"] = record["url"].replace(proof["commit"], scope["commit"])

        with self.changed_plan(replace_origin) as descriptor, \
                altered(source_pin, json.dumps(replacement_pin).encode()):
            self.assertTrue(pin_api["verify_sources"](descriptor, root=self.fixture))
            yield

    @contextmanager
    def alternate_127_proof_origin(self):
        """An authenticated globally-new proof ID is not necessarily authorized."""
        required = "overlap_ward_numbers_dec26.md"
        proof = self.plan["sources"][required]
        scope = self.plan["sources"][self.plan["decisions"][0]["review"]]
        alternate = scope["commit"] + ":" + proof["path"]
        self.assertNotIn(alternate, {x["id"] for x in self.before["evidence"]})
        self.assertNotEqual(alternate, proof["id"])
        # The later integration commit really contains both source files. Use its
        # existing exact origin certificate instead of forging any Git objects.
        source_pin = self.fixture / SOURCES
        replacement_pin = read(source_pin)
        self.assertIn(scope["commit"], replacement_pin["origins"])
        del replacement_pin["origins"][proof["commit"]]

        def replace_origin(descriptor):
            record = descriptor["sources"][required]
            record["commit"] = scope["commit"]
            record["id"] = alternate
            record["url"] = record["url"].replace(proof["commit"], scope["commit"])

        with self.changed_plan(replace_origin) as descriptor, \
                altered(source_pin, json.dumps(replacement_pin).encode()):
            self.assertTrue(pin_api["verify_sources"](descriptor, root=self.fixture))
            yield

    def test_archived_inputs_and_workflow_exact(self):
        _, frozen = history["verified_archive"](ROOT, self.plan)
        self.assertEqual(history["archived_suite"](frozen, PREDECESSOR),
                         history["HISTORICAL_113"] if PREDECESSOR == "1.13.0"
                         else history["SUCCESSOR_SUITE"])
        self.assertEqual(len(history["HISTORICAL_113"]), 11)
        self.assertEqual(len(history["SUCCESSOR_SUITE"]), 4)
        self.assertEqual(len(frozen), len(self.plan["archive"]))
        self.assertEqual(manager.git_blob(frozen["n1/milestones/ledger.json"].read_bytes()),
                         APPROVED["prior_ledger_blob"])
        self.assertEqual(manager.git_blob(frozen["n1/milestones/assessment.json"].read_bytes()),
                         APPROVED["prior_assessment_blob"])
        self.assertEqual(manager.git_blob(frozen["n1/milestones/test_grade_transition.py"].read_bytes()),
                         APPROVED["prior_test_blob"])
        self.assertEqual(manager.git_blob(frozen[".github/workflows/coordination.yml"].read_bytes()),
                         APPROVED["prior_workflow_blob"])
        # The historical runner must recurse into the prior exact workflow,
        # whose own first step replays Map 1.13 with actual Git provenance.
        self.assertEqual(history["archived_suite"](frozen, PREDECESSOR)[0],
                         ("n1/milestones/replay_grade_history.py", "--require-git", "--jobs", "2"))
        # Fail closed on an archive descriptor that omits the old reviewed program.
        bad = copy.deepcopy(self.plan)
        del bad["archive"]["n1/milestones/manage.py"]
        with self.assertRaises(ValueError):
            history["verified_archive"](ROOT, bad)

    def test_exact_authorized_recount_and_criteria(self):
        self.assertEqual(self.plan["version"], VERSION)
        self.assertEqual(self.plan["predecessor"], PREDECESSOR)
        rows = {(row["atom"], row["route"]): row for row in self.plan["decisions"]}
        self.assertEqual(len(rows), len(self.plan["decisions"]))
        self.assertEqual({k: F(row["weight"]) for k, row in rows.items()},
                         APPROVED["decisions"])
        self.assertEqual(set(self.plan["refused"]), APPROVED["held"])
        if DUAL_COMPLETION:
            self.assertEqual(list(rows), list(APPROVED["decisions"]))
            self.assertEqual(len({r["review"] for r in rows.values()}), 2)
            self.assertEqual(len({r["review_receipt"]["id"] for r in rows.values()}), 2)
        if VERSION=="1.35.0":
            self.assertEqual({r["review_receipt"]["id"] for r in rows.values()}, {8140526625,8140527248,8140527944})
            self.assertEqual(len({r["review"] for r in rows.values()}),3)
            self.assertEqual([r["status"] for r in self.plan["decisions"]],["partial","complete","complete"])
        if MIXED:
            self.assertEqual(list(rows), list(APPROVED["decisions"]))
            self.assertEqual({r["review_receipt"]["id"] for r in rows.values()}, {6515970024})
            self.assertEqual({self.plan["sources"][r["review"]]["id"] for r in rows.values()},
                             {"3c9b014d31aa13bc3e9c410446842cf9cca94cd9:n1/research/overlap_adjoint_20261205/overlap_schedule_review_claude_dec26.md"})
            self.assertEqual([r["status"] for r in self.plan["decisions"]], ["partial", "complete", "complete", "complete"])
        after = self.pending_assessment
        self.assertEqual(after["assessment_state"], "proposed")
        self.assertEqual(self.before_assessment["route_scores"][ROUTE], APPROVED["prior_score"])
        self.assertEqual(after["route_scores"][ROUTE], APPROVED["score"])
        self.assertEqual(after["main_only_route_scores"][ROUTE], APPROVED["score"])
        self.assertEqual(after["route_credit_breakdown"][ROUTE]["completed_weight"],
                         APPROVED["completed"])
        self.assertEqual(after["explicit_grade_count"], APPROVED["explicit_grades"])
        self.assertEqual(after["route_scores"][ROUTE] - self.before_assessment["route_scores"][ROUTE],
                         DELTA)
        self.assertEqual(after["atomic_gate_count"], 103)
        self.assertEqual(after["total_points"], 100)
        for key in ("status_counts", "atomic_status_counts"):
            expected = copy.deepcopy(self.before_assessment[key])
            changed = len(COMPLETE_ATOMS) if key == "atomic_status_counts" else (
                0 if MIXED or VERSION in {"1.33.0","1.34.0","1.35.0","1.37.0","1.38.0","1.39.0","1.40.0"} else 2 if VERSION == "1.32.0" else 3 if VERSION == "1.30.0" else len(COMPLETE_ATOMS))
            expected[ROUTE]["partial"] -= changed
            expected[ROUTE]["complete"] += changed
            self.assertEqual(after[key], expected)
        if COMPLETION:
            self.assertEqual(after["grade_counts"][ROUTE],
                             {
                                 "1.20.0": {"0": 0, "1": 74, "3/4": 21, "1/2": 8, "1/4": 0},
                                 "1.21.0": {"0": 0, "1": 76, "3/4": 19, "1/2": 8, "1/4": 0},
                                 "1.22.0": {"0": 0, "1": 78, "3/4": 17, "1/2": 8, "1/4": 0},
                                 "1.24.0": {"0": 0, "1": 79, "3/4": 17, "1/2": 7, "1/4": 0},
                                 "1.29.0": {"0": 0, "1": 83, "3/4": 17, "1/2": 3, "1/4": 0},
                                 "1.30.0": {"0": 0, "1": 87, "3/4": 13, "1/2": 3, "1/4": 0},
                                 "1.31.0": {"0": 0, "1": 91, "3/4": 9, "1/2": 3, "1/4": 0},
                                 "1.32.0": {"0": 0, "1": 94, "3/4": 7, "1/2": 2, "1/4": 0},
                                 "1.33.0": {"0": 0, "1": 95, "3/4": 6, "1/2": 2, "1/4": 0},
                                 "1.34.0": {"0": 0, "1": 96, "3/4": 5, "1/2": 2, "1/4": 0},
                                 "1.37.0": {"0": 0, "1": 100, "3/4": 3, "1/2": 0, "1/4": 0},
                                 "1.38.0": {"0": 0, "1": 101, "3/4": 2, "1/2": 0, "1/4": 0},
                                 "1.39.0": {"0": 0, "1": 102, "3/4": 1, "1/2": 0, "1/4": 0},
                                 "1.40.0": {"0": 0, "1": 103, "3/4": 0, "1/2": 0, "1/4": 0},
                             }[VERSION])
        if VERSION == "1.36.0":
            self.assertEqual(after["grade_counts"][ROUTE], {"0": 0, "1": 98, "3/4": 5, "1/2": 0, "1/4": 0})
        if VERSION=="1.35.0":
            self.assertEqual(after["grade_counts"][ROUTE], {"0":0,"1":98,"3/4":4,"1/2":1,"1/4":0})
        if VERSION == "1.23.0":
            self.assertEqual(after["grade_counts"][ROUTE],
                             {"0": 0, "1": 78, "3/4": 18, "1/2": 7, "1/4": 0})
        if VERSION == "1.25.0":
            self.assertEqual(after["grade_counts"][ROUTE],
                             {"0": 0, "1": 79, "3/4": 18, "1/2": 6, "1/4": 0})
        if VERSION == "1.26.0":
            self.assertEqual(after["grade_counts"][ROUTE],
                             {"0": 0, "1": 79, "3/4": 19, "1/2": 5, "1/4": 0})
        if VERSION == "1.27.0":
            self.assertEqual(after["grade_counts"][ROUTE],
                             {"0": 0, "1": 79, "3/4": 20, "1/2": 4, "1/4": 0})
        if MIXED:
            self.assertEqual(after["grade_counts"][ROUTE],
                             {"0": 0, "1": 82, "3/4": 18, "1/2": 3, "1/4": 0})
            old_parents = {m["id"]: m["routes"] for m in self.before["milestones"]}
            new_parents = {m["id"]: m["routes"] for m in self.pending["milestones"]}
            for atom in ("D03", "D04", "D07", "D10"):
                self.assertEqual(new_parents[atom], old_parents[atom], "rewritten parent aggregate")
        for route in after["route_scores"]:
            if route != ROUTE:
                self.assertEqual(after["route_scores"][route], self.before_assessment["route_scores"][route])
                self.assertEqual(after["main_only_route_scores"][route],
                                 self.before_assessment["main_only_route_scores"][route])
            self.assertEqual(after["route_credit_breakdown"][route]["completed_weight"],
                             self.before_assessment["route_credit_breakdown"][route]["completed_weight"]
                             + (COMPLETE_DELTA if route == ROUTE else F(0)))
        previous = leaf_records(self.before)
        current = leaf_records(self.pending)
        self.assertEqual(set(previous), set(current))
        self.assertEqual(sum((weight for _, weight in current.values()), F(0)), 100)
        for atom, (node, weight) in current.items():
            old_node, old_weight = previous[atom]
            self.assertEqual(weight, old_weight)
            self.assertEqual({k: v for k, v in node.items() if k != "routes"},
                             {k: v for k, v in old_node.items() if k != "routes"})
            for route, state in node["routes"].items():
                prior = old_node["routes"][route]
                if (atom, route) in APPROVED["decisions"]:
                    complete = (atom, route) in COMPLETE_ATOMS
                    self.assertEqual(manager.grade_of(prior), F(3,4) if complete and not (VERSION == "1.32.0" and atom == "D11") else F(1,2))
                    self.assertEqual(manager.grade_of(state), F(1) if complete else F(3, 4))
                    self.assertEqual(prior["status"], "partial")
                    self.assertEqual(state["status"], "complete" if complete else prior["status"])
                    self.assertEqual(state["closure_evidence"][:len(prior["closure_evidence"])],
                                     prior["closure_evidence"])
                    row = rows[(atom, route)]
                    names = [*row["proofs"], row["review"]]
                    prior_ids = {item["source"] for item in prior["closure_evidence"]}
                    expected_added = []
                    for name in names:
                        source_id = self.plan["sources"][name]["id"]
                        if source_id not in prior_ids:
                            expected_added.append(source_id)
                            prior_ids.add(source_id)
                    self.assertEqual([item["source"] for item in state["closure_evidence"]
                                      [len(prior["closure_evidence"]):]], expected_added)
                    if complete:
                        for key in (*manager.GRADE_FIELDS, "partial_status_review"):
                            self.assertNotIn(key, state)
                        self.assertEqual(state["closure_note"], row["grade_basis"])
                        self.assertEqual(state["completion_status_review"], self.plan["sources"][row["review"]]["id"])
                        self.assertEqual(state["remaining_condition"], "")
                        for key in ("hypothesis_checks", "excluded_claims", "next_action"):
                            self.assertEqual(state[key], row[key])
                        self.assertTrue(expected_added)
                    else:
                        self.assertEqual(state["grade_basis"], row["grade_basis"])
                        self.assertEqual(state["grade_review"]["reviewer"], row["reviewer"])
                elif VERSION == "1.32.0" and atom == "D05" and route == ROUTE:
                    expected = copy.deepcopy(prior)
                    adoption = self.plan["d05_adoption"]
                    expected["closure_note"] += " " + adoption["closure_note_append"]
                    expected["closure_evidence"] += [dict(source=self.plan["sources"][x["name"]]["id"], sections=x["sections"], scope=x["scope"]) for x in adoption["evidence"]]
                    self.assertEqual(state, expected)
                    self.assertEqual(manager.grade_of(state), 1)
                else:
                    self.assertEqual(state, prior, (atom, route))
        for (atom, route), grade in APPROVED["prior_grades"].items():
            self.assertEqual(manager.grade_of(previous[atom][0]["routes"][route]), grade)
            if (atom, route) in APPROVED["decisions"] and VERSION in {"1.35.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0"}:
                self.assertIn((atom, route), COMPLETE_ATOMS)
                self.assertEqual(manager.grade_of(current[atom][0]["routes"][route]), F(1))
            else:
                self.assertEqual(current[atom][0]["routes"][route],
                                 previous[atom][0]["routes"][route])
        self.assertEqual(self.pending["evidence"][:len(self.before["evidence"])], self.before["evidence"])
        audit = after["physical_supplier_audit"]
        self.assertEqual(audit["scope_grade_score_increment_rational"][ROUTE],
                         {"numerator": SCOPE_DELTA.numerator, "denominator": SCOPE_DELTA.denominator})
        proof_delta = DELTA if VERSION == "1.32.0" else COMPLETE_DELTA / 4
        self.assertEqual(audit["new_mathematical_score_increment_rational"][ROUTE],
                         {"numerator": proof_delta.numerator, "denominator": proof_delta.denominator})
        if MIXED or VERSION == "1.35.0":
            self.assertEqual(audit["completed_weight_increment_rational"][ROUTE],
                             {"numerator": COMPLETE_DELTA.numerator, "denominator": COMPLETE_DELTA.denominator})
        self.assertEqual(engine["validate"](vars(manager), self.pending, candidate=True), [])

    def test_candidate_is_not_a_publication(self):
        with self.fixture_modules(), absent(self.fixture / RECEIPT):
            # Candidate mode remains a deterministic local tool without receipt.
            pending = engine["replay"](vars(manager), VERSION, candidate=True)
            self.assertEqual(manager.exact_json(pending), manager.exact_json(self.pending))
            with self.assertRaises((OSError, ValueError)):
                engine["replay"](vars(manager), VERSION)
            with self.assertRaises(ValueError):
                engine["replay"](vars(manager), VERSION, candidate=False, receipt=False)
            self.assertTrue(engine["validate"](vars(manager), pending, candidate=False))
            self.assertTrue(manager.validate(pending))
        # A normal final published ledger must not silently validate as a local candidate.
        # The local candidate test path intentionally exercises missing receipt only.
        if not CANDIDATE:
            live = read(HERE / "ledger.json")
            self.assertTrue(engine["validate"](vars(manager), live, candidate=True))

    def test_malformed_decisions_rejected(self):
        def change_atom(p):
            p["decisions"][0]["atom"] = HELD_ATOM
        def duplicate(p):
            p["decisions"].append(copy.deepcopy(p["decisions"][0]))
        def set_row(field, value):
            return lambda p: p["decisions"][0].__setitem__(field, value)
        mutations = [
            ("held atom", change_atom),
            ("duplicate decision", duplicate),
            ("altered weight", set_row("weight", str(F(self.plan["decisions"][0]["weight"]) + F(1, 5)))),
            ("wrong status", set_row("status", "partial" if COMPLETION else "complete")),
            ("wrong grade", set_row("grade", "3/4" if COMPLETION else "1")),
            ("wrong prior grade", set_row("prior_grade", "1/4")),
            ("native historical route", set_row("route", "native_original")),
            ("same provider alias", set_row("reviewer_family", FORGED_FAMILY)),
            ("reviewer-name family mislabel", set_row("reviewer", FORGED_REVIEWER)),
            ("no proof references", set_row("proofs", [])),
            ("wrong proof section", set_row("proof_sections", {})),
            ("missing scope receipt", set_row("review_receipt", {})),
            ("refusal overlap", lambda p: p["refused"].append(p["decisions"][0]["atom"])),
        ]
        if COMPLETION:
            mutations.extend([
                ("wrong existing route", set_row("route", "wilson_majorana")),
                ("wrong prior half", set_row("prior_grade", "1/2")),
                ("empty completion hypotheses", set_row("hypothesis_checks", [])),
                ("empty completion exclusions", set_row("excluded_claims", [])),
                ("empty completion next action", set_row("next_action", "")),
            ])
        if VERSION in {"1.30.0", "1.31.0", "1.32.0", "1.33.0", "1.34.0","1.35.0", "1.36.0"}:
            def wrong_receipt_for(index):
                def change(p):
                    receipt = p["decisions"][index]["review_receipt"]
                    old = receipt["id"]
                    receipt["id"] = old + 1
                    receipt["url"] = receipt["url"].replace(str(old), str(old + 1))
                return change
            def wrong_sections_for(index):
                def change(p):
                    row = p["decisions"][index]
                    name = row["proofs"][0]
                    row["proof_sections"][name] += " (changed scope)"
                return change
            for index, atom in enumerate(APPROVED["decisions"]):
                mutations.extend([(f"wrong receipt for {atom}", wrong_receipt_for(index)),
                                  (f"wrong proof section for {atom}", wrong_sections_for(index))])
            mutations.append(("unauthorized held atom instead of reviewed one", set_row("atom", "E10.2")))
        if VERSION == "1.40.0":
            mutations.extend([
                ("wrong signed author", lambda p:p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("wrong comment ID", lambda p:p["decisions"][0]["review_receipt"].update(id=123)),
                ("changed original hypothesis", lambda p:p["decisions"][0].update(hypothesis_checks=["arbitrary volume-first exact-zero-mass window"])),
                ("fake held gate", lambda p:p["refused"].append("E07.2")),
                ("omitted proof", lambda p:p["decisions"][0]["proofs"].pop()),
            ])
        if VERSION == "1.39.0":
            mutations.extend([
                ("wrong signed author", lambda p:p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("wrong comment ID", lambda p:p["decisions"][0]["review_receipt"].update(id=123)),
                ("changed original hypothesis", lambda p:p["decisions"][0].update(hypothesis_checks=["unrestricted raw history"])),
                ("released held gate", lambda p:p["refused"].remove("D01.2")),
                ("omitted proof", lambda p:p["decisions"][0]["proofs"].pop()),
            ])
        if VERSION == "1.38.0":
            mutations.extend([
                ("wrong signed author", lambda p:p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("wrong comment ID", lambda p:p["decisions"][0]["review_receipt"].update(id=123)),
                ("changed original hypothesis", lambda p:p["decisions"][0].update(hypothesis_checks=["unrestricted"])),
                ("released held gate", lambda p:p["refused"].remove("E07.2")),
                ("omitted proof", lambda p:p["decisions"][0]["proofs"].pop()),
            ])
        if VERSION == "1.37.0":
            mutations.extend([
                ("shared signed receipt", lambda p:p["decisions"][0].update(review_receipt=p["decisions"][1]["review_receipt"])),
                ("wrong signed author", lambda p:p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("changed original hypothesis", lambda p:p["decisions"][1].update(hypothesis_checks=["unrestricted"])),
                ("released held gate", lambda p:p["refused"].remove("E12.2")),
                ("omitted proof", lambda p:p["decisions"][1]["proofs"].pop()),
            ])
        if VERSION == "1.36.0":
            mutations.extend([
                ("full completion instead of the signed partial", lambda p: p["decisions"][0].update(status="complete", grade="1")),
                ("dropped limits", set_row("grade_basis", "All of D01.2 is proved.")),
                ("released hold", lambda p: p["refused"].remove("E07.2")),
                ("wrong comment author", lambda p: p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("omitted proof", lambda p: p["decisions"][0]["proofs"].pop()),
            ])
        if VERSION=="1.35.0":
            mutations.extend([("shared receipt",lambda p:p["decisions"][1].update(review_receipt=p["decisions"][2]["review_receipt"])),("false completion E07",lambda p:p["decisions"][0].update(status="complete",grade="1")),("wrong proof scope",lambda p:p["decisions"][1].update(excluded_claims=["unrestricted"]))])
        if VERSION == "1.34.0":
            mutations.extend([
                ("fake GitHub review submission", lambda p: p["decisions"][0].update(review_receipt={"id":8120348280,"commit":p["decisions"][0]["review_receipt"]["commit"],"url":p["decisions"][0]["review_receipt"]["url"].replace("#issuecomment-","#pullrequestreview-")})),
                ("wrong comment author", lambda p: p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("altered signed comment URL", lambda p: p["decisions"][0]["review_receipt"].update(url=p["decisions"][0]["review_receipt"]["url"].replace("8120348280","8120348281"),id=8120348281)),
                ("widened scope", lambda p: p["decisions"][0].update(excluded_claims=["no limitations"])),
                ("remove original current contact requirement", lambda p: p["decisions"][0].update(hypothesis_checks=["renormalized stress only"])),
            ])
        if VERSION == "1.33.0":
            mutations.extend([
                ("fake GitHub review submission", lambda p: p["decisions"][0].update(review_receipt={"id":6075890006,"commit":p["decisions"][0]["review_receipt"]["commit"],"url":p["decisions"][0]["review_receipt"]["url"]+"#pullrequestreview-6075890006"})),
                ("wrong PR author", lambda p: p["decisions"][0]["review_receipt"].update(author_id=1)),
                ("wrong receipt kind", lambda p: p["decisions"][0]["review_receipt"].update(kind="review_submission")),
                ("altered signed PR URL", lambda p: p["decisions"][0]["review_receipt"].update(url=p["decisions"][0]["review_receipt"]["url"].replace("/1048","/1051"))),
                ("widened scope", lambda p: p["decisions"][0].update(excluded_claims=["no limitations"])),
                ("changed vacuum clause", lambda p: p["decisions"][0].update(hypothesis_checks=["shift H only"])),
            ])
        if VERSION == "1.32.0":
            mutations.extend([("changed D05 adoption", lambda p: p["d05_adoption"].update(closure_note_append="forged")), ("removed D05 evidence", lambda p: p["d05_adoption"].update(evidence=[])), ("wrong D11 prior 3/4", lambda p: p["decisions"][1].update(prior_grade="3/4"))])
        if VERSION == "1.29.0":
            mutations.extend([("wrong F09 receipt ID", lambda p: p["decisions"][0]["review_receipt"].update(id=6517343813, url=p["decisions"][0]["review_receipt"]["url"].replace("6517343812", "6517343813"))),
                              ("wrong atom-specific scope", set_row("review_sections", "§2 PR 960")),
                              ("other equally weighted partial", set_row("atom", "F05"))])
        if VERSION == "1.24.0":
            def alternate_equal_weight(p):
                p["decisions"][0]["atom"] = "F09"
                p["refused"] = [atom for atom in p["refused"] if atom != "F09"]
            mutations.append(("other equal-weight 3/4 partial instead of F10", alternate_equal_weight))
            required_proofs = {"overlap_norm_charges_dec26.md", "overlap_stress_generators_dec26.md"}
            self.assertTrue(required_proofs <= set(self.plan["decisions"][0]["proofs"]))
            def omitted(name):
                def change(p):
                    row = p["decisions"][0]
                    row["proofs"].remove(name)
                    del row["proof_sections"][name]
                return change
            for name in sorted(required_proofs):
                mutations.append(("omitted " + name, omitted(name)))
            alternatives = [name for name in self.plan["decisions"][0]["proofs"]
                            if name not in required_proofs]
            if alternatives:
                def replaced(p):
                    row = p["decisions"][0]
                    target = "overlap_norm_charges_dec26.md"
                    row["proofs"].remove(target)
                    del row["proof_sections"][target]
                    # Substitute another existing proof reference, not an added fake blob.
                    row["proof_sections"][alternatives[0]] = "substitute for required F10 norm proof"
                mutations.append(("substituted older proof for F10 norm proof", replaced))
        if VERSION == "1.23.0":
            mutations.extend([
                ("other equal-weight default partial instead of E13.2", set_row("atom", "D01.2")),
                ("other active route", set_row("route", "wilson_majorana")),
            ])
        if VERSION == "1.25.0":
            mutations.extend([
                ("other equal-weight default partial instead of E10.2", set_row("atom", "E15.2")),
                ("other active route", set_row("route", "wilson_majorana")),
            ])
            required = "overlap_field_equations_dec26.md"
            self.assertIn(required, self.plan["decisions"][0]["proofs"])
            def omit_exact(p):
                row = p["decisions"][0]
                row["proofs"].remove(required)
                del row["proof_sections"][required]
            mutations.append(("missing exact new E10.2 proof", omit_exact))
        if VERSION == "1.26.0":
            mutations.extend([
                ("other equal-weight default partial instead of E08.2", set_row("atom", "D01.2")),
                ("other active route", set_row("route", "wilson_majorana")),
            ])
            required = "overlap_complete_breaking_dec26.md"
            self.assertIn(required, self.plan["decisions"][0]["proofs"])
            def omit_exact(p):
                row = p["decisions"][0]
                row["proofs"].remove(required)
                del row["proof_sections"][required]
            mutations.append(("missing exact new E08.2 proof", omit_exact))
        if VERSION == "1.27.0":
            def other_default(p):
                p["decisions"][0].update(atom="D01.2", weight="8/5")
            mutations.extend([
                ("other default partial instead of E15.2", other_default),
                ("other same-weight already reviewed partial", set_row("atom", "E16.2")),
                ("other active route", set_row("route", "wilson_majorana")),
            ])
            required = "overlap_ward_numbers_dec26.md"
            self.assertIn(required, self.plan["decisions"][0]["proofs"])
            def omit_exact(p):
                row = p["decisions"][0]
                row["proofs"].remove(required)
                del row["proof_sections"][required]
            mutations.append(("missing exact new E15.2 proof", omit_exact))
        if MIXED:
            def edit_completion(i, **change):
                return lambda p: p["decisions"][i].update(change)
            def omit_proof(p):
                row = p["decisions"][1]
                name = "overlap_joint_schedule_contacts_dec26.md"
                row["proofs"].remove(name)
                del row["proof_sections"][name]
            def wrong_joint_receipt(p):
                receipt = p["decisions"][2]["review_receipt"]
                prior = receipt["id"]
                receipt.update(id=prior + 1, url=receipt["url"].replace(str(prior), str(prior + 1)))
            mutations.extend([
                ("missing mixed decision", lambda p: p["decisions"].pop()),
                ("reversed mixed decision order", lambda p: p["decisions"].reverse()),
                ("completion wrong atom", edit_completion(1, atom="D06.2")),
                ("completion wrong grade", edit_completion(2, grade="3/4")),
                ("completion wrong prior grade", edit_completion(3, prior_grade="1/2")),
                ("completion requires hypotheses", edit_completion(1, hypothesis_checks=[])),
                ("completion requires exclusions", edit_completion(2, excluded_claims=[])),
                ("completion requires next action", edit_completion(3, next_action="")),
                ("missing required exact joint proof", omit_proof),
                ("wrong joint scope receipt", wrong_joint_receipt),
                ("changed held collection", lambda p: p["refused"].pop()),
            ])
        if DUAL_COMPLETION:
            def second(field, value):
                return lambda p: p["decisions"][1].__setitem__(field, value)
            def reused_scope(p):
                p["decisions"][1]["review"] = p["decisions"][0]["review"]
                p["decisions"][1]["review_receipt"] = copy.deepcopy(p["decisions"][0]["review_receipt"])
            mutations.extend([
                ("missing second completion", lambda p: p["decisions"].pop()),
                ("reversed completion order", lambda p: p["decisions"].reverse()),
                ("second wrong route", second("route", "wilson_majorana")),
                ("second wrong atom", second("atom", HELD_ATOM)),
                ("second wrong weight", second("weight", "1" if VERSION == "1.21.0" else str(F(self.plan["decisions"][1]["weight"]) + F(1, 5)))),
                ("second wrong status", second("status", "partial")),
                ("second wrong grade", second("grade", "3/4")),
                ("second wrong prior grade", second("prior_grade", "1/2")),
                ("second missing proof", second("proofs", [])),
                ("second empty hypotheses", second("hypothesis_checks", [])),
                ("second empty exclusions", second("excluded_claims", [])),
                ("second empty next action", second("next_action", "")),
                ("second reused scope", reused_scope),
            ])
        with self.fixture_modules():
            self.assertEqual(engine["validate"](vars(manager), self.pending, candidate=True), [])
            for name, mutation in mutations:
                with self.subTest(name=name), self.changed_plan(mutation):
                    with self.assertRaises((KeyError, ValueError, TypeError)):
                        engine["replay"](vars(manager), VERSION, candidate=True)
            # The separate declared provider is not proof that the actual
            # named reviewer came from that provider. Check the precise guard,
            # rather than accepting rejection from a downstream checksum.
            with self.changed_plan(set_row("reviewer", FORGED_REVIEWER)):
                with self.assertRaisesRegex(ValueError, "cross-family"):
                    engine["replay"](vars(manager), VERSION, candidate=True)
            if VERSION == "1.25.0":
                with self.alternate_125_proof_origin():
                    with self.assertRaisesRegex(ValueError, "exact globally new direct E10[.]2 proof"):
                        engine["replay"](vars(manager), VERSION, candidate=True)
            if VERSION == "1.26.0":
                with self.alternate_126_proof_origin():
                    with self.assertRaisesRegex(ValueError, "exact globally new direct E08[.]2 proof"):
                        engine["replay"](vars(manager), VERSION, candidate=True)

            if VERSION == "1.27.0":
                with self.alternate_127_proof_origin():
                    with self.assertRaisesRegex(ValueError, "exact globally new direct E15[.]2 proof"):
                        engine["replay"](vars(manager), VERSION, candidate=True)
                def wrong_scope_receipt(p):
                    row = p["decisions"][0]["review_receipt"]
                    old = row["id"]
                    row["id"] = old + 1
                    row["url"] = row["url"].replace(str(old), str(row["id"]))
                with self.changed_plan(wrong_scope_receipt):
                    with self.assertRaisesRegex(ValueError, "exact E15[.]2 rational-certificate scope receipt"):
                        engine["replay"](vars(manager), VERSION, candidate=True)

    def test_source_and_frozen_artifact_substitution(self):
        with self.fixture_modules():
            self.assertEqual(engine["validate"](vars(manager), self.pending, candidate=True), [])
            for source in self.plan["sources"].values():
                file = self.fixture / source["path"]
                with self.subTest(path=source["path"]), altered(file, file.read_bytes() + b"\n"):
                    with self.assertRaises(ValueError):
                        pin_api["verify_sources"](self.plan, root=self.fixture)
            archive = self.fixture / "n1/milestones/history" / PRIOR_STEM
            file = archive / "assessment.json"
            with altered(file, file.read_bytes() + b"\n"):
                with self.assertRaises(ValueError):
                    pin_api["verify_sources"](self.plan, root=self.fixture)
            source_pin = self.fixture / SOURCES
            corrupt = read(source_pin)
            if VERSION in {"1.35.0", "1.36.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0"}:
                corrupt["origins"] = {}
            else:
                corrupt["ancestry"] = []
            with altered(source_pin, json.dumps(corrupt).encode()):
                with self.assertRaises(ValueError):
                    pin_api["verify_sources"](self.plan, root=self.fixture)

            # A real reachable ancestor is not enough: relabel the new scope
            # receipt to the earlier scientific proof commit, keeping the
            # actual proof origin tree and all main source bytes unchanged.
            # That authentic earlier tree does not contain the later scope note.
            original_pin = read(source_pin)
            proof = next(src for src in self.plan["sources"].values()
                         if src["kind"] == "proof_note")
            scope_name, scope = next((name, src) for name, src in self.plan["sources"].items()
                                     if src["kind"] == "scope_review")
            if VERSION in {"1.35.0", "1.36.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0"}:
                # Each new source is already tied to exactly source_main, so
                # corrupt each distinct authentic external receipt instead.
                for row in self.plan["decisions"]:
                    review_artifact = self.fixture / row["review_receipt"]["comment_record_path"]
                    with altered(review_artifact, review_artifact.read_bytes()+b"\n"):
                        with self.assertRaisesRegex(ValueError, "external comment record|exact signed comment changed"):
                            engine["replay"](vars(manager), VERSION, candidate=True)
                return
            if VERSION == "1.34.0":
                # An authentic alternate origin may contain identical reviewed
                # bytes but is not the exact inspected/merged provenance.
                review_artifact = self.fixture / self.plan["decisions"][0]["review_receipt"]["comment_record_path"]
                with altered(review_artifact, review_artifact.read_bytes()+b"\n"):
                    with self.assertRaisesRegex(ValueError, "external comment record|exact signed comment changed"):
                        engine["replay"](vars(manager), VERSION, candidate=True)
                inspected = next((name, src) for name, src in self.plan["sources"].items()
                                 if src["kind"] == "proof_note" and src["commit"] != scope["commit"])
                for name, src in ((scope_name, scope), inspected, (Path(proof["path"]).name, proof)):
                    alternate = self.plan["source_main"]["commit"]
                    self.assertNotEqual(src["commit"], alternate)
                    relabelled_pin = copy.deepcopy(original_pin)
                    folders = {"/".join(src["path"].split("/")[:i])
                               for i in range(len(src["path"].split("/")))}
                    relabelled_pin["origins"][alternate] = {
                        "commit": original_pin["commit"],
                        "trees": {folder: original_pin["trees"][folder] for folder in folders}}
                    if not any(n != name and x["commit"] == src["commit"] for n,x in self.plan["sources"].items()):
                        del relabelled_pin["origins"][src["commit"]]
                    def relabel_main(descriptor):
                        record = descriptor["sources"][name]
                        record["commit"] = alternate
                        record["id"] = alternate + ":" + record["path"]
                        record["url"] = record["url"].replace(src["commit"], alternate)
                        if name == scope_name:
                            descriptor["decisions"][0]["review_receipt"]["commit"] = alternate
                    with self.subTest(alternate_origin=name), self.changed_plan(relabel_main) as relabelled, \
                            altered(source_pin, json.dumps(relabelled_pin).encode()):
                        self.assertTrue(pin_api["verify_sources"](relabelled, root=self.fixture))
                        with self.assertRaisesRegex(ValueError, "exact cross-family E13[.]2"):
                            engine["replay"](vars(manager), VERSION, candidate=True)
                return
            if VERSION == "1.29.0":
                # The two verbatim sources share one extraction origin. An
                # authenticated main merge is another real tree containing
                # these exact bytes, but is not the reviewed extraction head.
                self.assertEqual(proof["commit"], scope["commit"])
                for name, src in ((scope_name, scope), (Path(proof["path"]).name, proof)):
                    alternate = self.plan["source_main"]["commit"]
                    self.assertNotEqual(src["commit"], alternate)
                    relabelled_pin = copy.deepcopy(original_pin)
                    folders = {"/".join(src["path"].split("/")[:i])
                               for i in range(len(src["path"].split("/")))}
                    relabelled_pin["origins"][alternate] = {
                        "commit": original_pin["commit"],
                        "trees": {folder: original_pin["trees"][folder] for folder in folders}}
                    def relabel_main(descriptor):
                        record = descriptor["sources"][name]
                        record["commit"] = alternate
                        record["id"] = alternate + ":" + record["path"]
                        record["url"] = record["url"].replace(src["commit"], alternate)
                        for decision in descriptor["decisions"]:
                            if decision["review"] == name:
                                decision["review_receipt"]["commit"] = alternate
                    with self.subTest(alternate_origin=name), self.changed_plan(relabel_main) as relabelled, \
                            altered(source_pin, json.dumps(relabelled_pin).encode()):
                        self.assertTrue(pin_api["verify_sources"](relabelled, root=self.fixture))
                        with self.assertRaises(ValueError):
                            engine["replay"](vars(manager), VERSION, candidate=True)
                return
            self.assertNotEqual(proof["commit"], scope["commit"])
            self.assertIn(proof["commit"], original_pin["origins"])
            self.assertIn(scope["commit"], original_pin["origins"])
            relabelled_pin = copy.deepcopy(original_pin)
            if not any(src["commit"] == scope["commit"] and name != scope_name
                       for name, src in self.plan["sources"].items()):
                del relabelled_pin["origins"][scope["commit"]]

            def relabel_ancestor(descriptor):
                record = descriptor["sources"][scope_name]
                record["commit"] = proof["commit"]
                record["id"] = proof["commit"] + ":" + record["path"]
                record["url"] = record["url"].replace(scope["commit"], proof["commit"])
                for decision in descriptor["decisions"]:
                    if decision["review"] == scope_name:
                        decision["review_receipt"]["commit"] = proof["commit"]

            with self.changed_plan(relabel_ancestor) as relabelled, \
                    altered(source_pin, json.dumps(relabelled_pin).encode()):
                with self.assertRaises((ValueError, KeyError)):
                    pin_api["verify_sources"](relabelled, root=self.fixture)

    def test_unreviewed_ledger_changes_rejected(self):
        mutations = (
            ("changed completion", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(status="partial" if COMPLETION else "complete")),
            ("unapproved nondecision atom", lambda d: leaf_records(d)[HELD_ATOM][0]["routes"][ROUTE].update(**({"status":"partial", "grade":F(3,4)} if VERSION == "1.40.0" else {"grade":HELD_MUTATION_GRADE}))),
            ("rewritten original criterion", lambda d: leaf_records(d)[ATOM][0]["acceptance"].append("forged criterion")),
            ("rewritten prior grade basis", lambda d: leaf_records(d)["E14.2"][0]["routes"][ROUTE].update(grade_basis="forged")),
            ("source deleted", lambda d: d["evidence"].pop()),
            ("forged reviewer approval", lambda d: d["scoring_revision"].update(review_status="accepted")),
        )
        if COMPLETION:
            mutations += (
                ("explicit grade-one injection", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(grade=F(1))),
                ("forged completion scope", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(completion_status_review="forged")),
                ("stale remaining condition", lambda d: leaf_records(d)[ATOM][0]["routes"][ROUTE].update(remaining_condition="forged")),
            )
        if MIXED:
            mutations += (
                ("false D04.2 partial", lambda d: leaf_records(d)["D04.2"][0]["routes"][ROUTE].update(status="partial")),
                ("forged D07.2 scope", lambda d: leaf_records(d)["D07.2"][0]["routes"][ROUTE].update(completion_status_review="forged")),
                ("stale D10.2 remaining condition", lambda d: leaf_records(d)["D10.2"][0]["routes"][ROUTE].update(remaining_condition="forged")),
                ("false parent completion", lambda d: next(m for m in d["milestones"] if m["id"] == "D04")["routes"][ROUTE].update(status="complete")),
            )
        if DUAL_COMPLETION:
            mutations += (
                ("second changed completion", lambda d: leaf_records(d)[SECOND_ATOM][0]["routes"][ROUTE].update(status="partial")),
                ("second implicit grade forgery", lambda d: leaf_records(d)[SECOND_ATOM][0]["routes"][ROUTE].update(grade=F(1))),
                ("second forged scope", lambda d: leaf_records(d)[SECOND_ATOM][0]["routes"][ROUTE].update(completion_status_review="forged")),
            )
        for name, edit in mutations:
            wrong = copy.deepcopy(self.pending)
            edit(wrong)
            with self.subTest(name=name):
                self.assertTrue(engine["validate"](vars(manager), wrong, candidate=True))
        wrong_version = copy.deepcopy(self.pending)
        wrong_version["map_version"] = "1.99.0"
        self.assertTrue(manager.validate(wrong_version, candidate=True))

    def test_independent_coordinator_exact_candidate_recount(self):
        independent = runpy.run_path(str(ROOT / "coordination/grade_transition.py"))
        with self.fixture_modules(pending=True):
            routes = set(self.pending_assessment["route_scores"])
            old = independent["validate_transition"](vars(coord), self.pending_assessment,
                    routes, self.pending_project, candidate=True, published=False)
            self.assertEqual(old["map_version"], PREDECESSOR)
            with self.assertRaises((coord.Invalid, ValueError)):
                independent["validate_transition"](vars(coord), self.pending_assessment,
                        routes, self.pending_project, candidate=False, published=False)
            with self.assertRaises((coord.Invalid, ValueError)):
                independent["validate_transition"](vars(coord), self.pending_assessment,
                        routes, self.pending_project, candidate=True, published=True)
            for name, edit in (
                ("graded total", lambda a: a["route_scores"].update({ROUTE: APPROVED["score"] + F(1, 5)})),
                ("completed weight", lambda a: a["route_credit_breakdown"][ROUTE].update(completed_weight=F(60))),
                ("wrong scope audit", lambda a: a["physical_supplier_audit"]["scope_grade_score_increment_rational"]
                                                .update({ROUTE: {"numerator": 99, "denominator": 5}})),
                ("false full closure", lambda a: a.update(assessment_state="reviewed")),
                ("false mathematical increment", lambda a: a["physical_supplier_audit"]["new_mathematical_score_increment_rational"]
                                                .update({ROUTE: {"numerator": 99, "denominator": 5}})),
            ):
                bad = copy.deepcopy(self.pending_assessment)
                edit(bad)
                with self.subTest(name=name), self.assertRaises((coord.Invalid, ValueError)):
                    independent["validate_transition"](vars(coord), bad, routes,
                            self.pending_project, candidate=True, published=False)
            # Independent ledger checking, not just the copied totals.
            with self.changed_plan(lambda p: p["decisions"].append(copy.deepcopy(p["decisions"][0]))):
                with self.assertRaises((coord.Invalid, ValueError)):
                    independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)
            with self.changed_plan(lambda p: p["decisions"][0].update(
                    reviewer=FORGED_REVIEWER)):
                with self.assertRaisesRegex(ValueError, "cross-family"):
                    independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)
            if VERSION == "1.25.0":
                with self.alternate_125_proof_origin():
                    with self.assertRaisesRegex(ValueError, "exact independently reviewed E10[.]2 proof"):
                        independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)
            if VERSION == "1.26.0":
                with self.alternate_126_proof_origin():
                    with self.assertRaisesRegex(ValueError, "exact independently reviewed E08[.]2 proof"):
                        independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)
            if VERSION == "1.27.0":
                with self.alternate_127_proof_origin():
                    with self.assertRaisesRegex(ValueError, "exact independently reviewed E15[.]2 proof"):
                        independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                            self.pending_project, candidate=True, published=False)
            if MIXED:
                def wrong_receipt(p):
                    rec = p["decisions"][3]["review_receipt"]
                    prev = rec["id"]
                    rec.update(id=prev + 1, url=rec["url"].replace(str(prev), str(prev + 1)))
                for mutate in (lambda p: p["decisions"].pop(),
                               lambda p: p["decisions"].reverse(), wrong_receipt,
                               lambda p: p["decisions"][1].update(status="partial"),
                               lambda p: p["decisions"][2].update(excluded_claims=[]),
                               lambda p: p["decisions"][3].update(prior_grade="1/2")):
                    with self.changed_plan(mutate):
                        with self.assertRaises((coord.Invalid, ValueError)):
                            independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                                self.pending_project, candidate=True, published=False)
            if DUAL_COMPLETION:
                def reused_scope(p):
                    p["decisions"][1]["review"] = p["decisions"][0]["review"]
                    p["decisions"][1]["review_receipt"] = copy.deepcopy(p["decisions"][0]["review_receipt"])
                for mutate in (lambda p: p["decisions"].pop(),
                               lambda p: p["decisions"].reverse(), reused_scope,
                               lambda p: p["decisions"][1].update(weight="1" if VERSION == "1.21.0" else str(F(p["decisions"][1]["weight"]) + F(1, 5))),
                               lambda p: p["decisions"][1].update(status="partial")):
                    with self.changed_plan(mutate):
                        with self.assertRaises((coord.Invalid, ValueError)):
                            independent["validate_transition"](vars(coord), self.pending_assessment, routes,
                                self.pending_project, candidate=True, published=False)

    def test_reviewed_receipt_and_publication(self):
        if CANDIDATE:
            # Explicit local flag only: the real receipt does not yet exist.
            with self.fixture_modules(), absent(self.fixture / RECEIPT):
                with self.assertRaises((ValueError, OSError)):
                    pin_api["verify_review"](self.plan, root=self.fixture)
            return
        # Default CI path demands exact accepted current bytes, not a synthetic
        # receipt or a proposed ledger. The earlier candidate tests are additional.
        live = read(HERE / "ledger.json")
        assessment = read(HERE / "assessment.json")
        self.assertEqual(live["map_version"], VERSION)
        self.assertEqual(assessment["assessment_state"], "reviewed")
        self.assertEqual(engine["validate"](vars(manager), live), [])
        self.assertEqual(manager.exact_json(engine["replay"](vars(manager), VERSION)),
                         manager.exact_json(live))
        verified = pin_api["verify_review"](self.plan, root=ROOT)
        pin_api["verify_programs"](self.plan, verified, root=ROOT)
        self.assertEqual(verified["blobs"]["n1/milestones/ledger.json"],
                         manager.git_blob((manager.exact_json(self.pending) + "\n").encode()))
        self.assertEqual(verified["blobs"]["n1/milestones/assessment.json"],
                         manager.git_blob((manager.exact_json(self.pending_assessment) + "\n").encode()))
        for field, value in (("candidate", "c" * 40), ("reviewer", self.plan["implementation_authors"][0]),
                             ("commit", "0" * 40)):
            record_path = self.fixture / RECEIPT
            changed = read(record_path)
            changed[field] = value
            with self.subTest(field=field), altered(record_path, json.dumps(changed).encode()):
                with self.assertRaises((ValueError, OSError)):
                    pin_api["verify_review"](self.plan, root=self.fixture)
        current = self.fixture / "n1/milestones/grade_transition.py"
        with altered(current, current.read_bytes() + b"\n# extra unreviewed code\n"):
            with self.assertRaises((ValueError, OSError)):
                pin_api["verify_programs"](self.plan, verified, root=self.fixture)
        pin_file = self.fixture / REVIEW_PIN
        corrupt = read(pin_file)
        corrupt["commit"] = corrupt["reading"]["candidate"]["commit"]
        with altered(pin_file, json.dumps(corrupt).encode()):
            with self.assertRaises((ValueError, OSError)):
                pin_api["verify_review"](self.plan, root=self.fixture)

        # The full coordinator publication check includes the post-assessment
        # immutable coordination pin, not merely its arithmetic recount.
        project = read(ROOT / "coordination/project.json")
        tasks = read(ROOT / "coordination/tasks.json")
        raw = (HERE / "assessment.json").read_bytes()
        coord.validate(project, assessment, tasks, raw, published=True)


class HistoricalAlternateAnchor(unittest.TestCase):
    def test_recursive_read_only_object_anchor(self):
        # A long chain of frozen historical runners must retain the actual
        # outer commit without altering those archived programs or refs.
        import os
        import subprocess
        old = HERE / "history/map_1_19_0/programs/n1/milestones/replay_grade_history.py"
        live = HERE / "replay_grade_history.py"
        code = r"""
import os, pathlib, runpy, subprocess, sys, tempfile
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args]).decode().strip()
live, archived = [runpy.run_path(path) for path in sys.argv[1:]]
with tempfile.TemporaryDirectory() as directory:
    home = pathlib.Path(directory)
    root = home / "repo0"
    subprocess.run(["git", "init", "-q", "--object-format=sha1", str(root)], check=True)
    git(root, "-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "-q", "--allow-empty", "-m", "exact outer object")
    sha = git(root, "rev-parse", "HEAD")
    prior = root
    for depth in range(1, 10):
        snap = home / ("repo" + str(depth))
        # Repeated new wrappers reset the chain; six following unmodified
        # archived wrappers exercise the deepest legacy replay.
        (live if depth <= 3 else archived)["attach_git_objects"](prior, snap, sha)
        assert git(snap, "rev-parse", "HEAD") == sha
        assert git(snap, "rev-parse", "refs/remotes/origin/main") == sha
        prior = snap
    assert os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"].split(os.pathsep)[0] == str(root / ".git/objects")
    assert subprocess.run(["git", "-C", str(prior), "cat-file", "-e", "f"*40],
                          capture_output=True).returncode != 0
"""
        env = dict(os.environ)
        env.pop("GIT_ALTERNATE_OBJECT_DIRECTORIES", None)
        for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_OBJECT_DIRECTORY"):
            env.pop(key, None)
        result = subprocess.run([sys.executable, "-I", "-B", "-c", code, str(live), str(old)],
                                env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


# Focused exact-Git replay mechanism test. This miniature repository exercises
# the frozen pre-direct-anchor archived implementation and the current traversal;
# it supplements, rather than substitutes for, the full immutable history run.
DISKFIX_ORIGINAL = (HERE / "history/map_1_19_0/programs/n1/milestones/replay_grade_history.py").read_bytes()
DISKFIX_RUNNER_REL=history['RUNNER_REL']

def diskfix_write(root,p,raw):
    f=root/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(raw)

def diskfix_git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],stderr=subprocess.STDOUT).decode().strip()

def diskfix_commit(root):
    diskfix_git(root,'add','.');diskfix_git(root,'commit','-qm','fixture');return {'commit':diskfix_git(root,'rev-parse','HEAD'),'tree':diskfix_git(root,'rev-parse','HEAD^{tree}')}

DISKFIX_LEAF=b'import os, pathlib\nwith open(os.environ["LEAF_LOG"],"a") as f: f.write(str(pathlib.Path.cwd())+"|"+__file__+"\\n")\n'

def diskfix_workflow(suite):return ('\n'.join('run: python3 -I -B '+' '.join(x) for x in suite)+'\n').encode()

def diskfix_archive(root,pred,version,source):
    path=root/'n1/milestones/history'/('map_'+pred.replace('.','_'))
    required={'n1/milestones/'+n for n in history['DOCUMENTS']}|set(history['TOP_DOCS'])|{'.github/workflows/coordination.yml','n1/milestones/manage.py','n1/milestones/published_pin.py','coordination/manage.py'}
    if pred=='1.13.0': required|={'n1/milestones/'+n for n in ['partial_grade_published_pin.py','overlap_partial_grade_1_13.py','test_overlap_spin.py','test_graded_scoring.py','test_overlap_partial_grade.py']}
    else: required|={'n1/milestones/'+n for n in ['grade_transition.py','grade_transition_pin.py','replay_grade_history.py','test_grade_transition.py']}|{'coordination/grade_transition.py'}
    pins={}
    for p in sorted(required):
        raw=(root/p).read_bytes(); dest=history['archive_file'](path,p);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw);pins[p]=history['git_blob'](raw)
    plan={'version':version,'predecessor':pred,'source_main':source,'archive':pins}
    diskfix_write(root,'n1/milestones/grade_transitions/map_'+version.replace('.','_')+'.json',json.dumps(plan).encode())
    return plan

class IterativeHistoricalTraversal(unittest.TestCase):
    def setUp(self):
        self.t=tempfile.TemporaryDirectory(prefix='diskfix-test-');self.base=Path(self.t.name);self.addCleanup(self.t.cleanup)
        self.root=self.base/'root';self.root.mkdir();diskfix_git(self.root,'init','-q');diskfix_git(self.root,'config','user.name','fixture');diskfix_git(self.root,'config','user.email','fixture@example.invalid')
        all_leaves={p for p,*_ in history['HISTORICAL_113']+history['SUCCESSOR_SUITE'] if p!=DISKFIX_RUNNER_REL}
        for p in all_leaves:diskfix_write(self.root,p,DISKFIX_LEAF)
        for n in history['DOCUMENTS']:diskfix_write(self.root,'n1/milestones/'+n,b'fixture')
        for p in history['TOP_DOCS']:diskfix_write(self.root,p,b'fixture')
        for p in ['n1/milestones/published_pin.py','n1/milestones/partial_grade_published_pin.py','n1/milestones/overlap_partial_grade_1_13.py','n1/milestones/grade_transition.py','n1/milestones/grade_transition_pin.py','coordination/grade_transition.py']:diskfix_write(self.root,p,b'# fixture')
        diskfix_write(self.root,DISKFIX_RUNNER_REL,DISKFIX_ORIGINAL);diskfix_write(self.root,'n1/research/marker.txt',b'outer input');diskfix_write(self.root,'README.md',b'root outer')
        diskfix_write(self.root,'n1/milestones/ledger.json',b'{"map_version":"1.13.0"}');diskfix_write(self.root,'.github/workflows/coordination.yml',diskfix_workflow(history['HISTORICAL_113']));self.s13=diskfix_commit(self.root)
        diskfix_archive(self.root,'1.13.0','1.14.0',self.s13);diskfix_write(self.root,'n1/milestones/ledger.json',b'{"map_version":"1.14.0"}');diskfix_write(self.root,'.github/workflows/coordination.yml',diskfix_workflow(history['SUCCESSOR_SUITE']));self.s14=diskfix_commit(self.root)
        self.plan=diskfix_archive(self.root,'1.14.0','1.15.0',self.s14);diskfix_write(self.root,'n1/milestones/ledger.json',b'{"map_version":"1.15.0"}');diskfix_commit(self.root)
        self.folder=self.base/'stages';self.folder.mkdir();self.log=self.base/'leaf.log';self.old=os.environ.get('LEAF_LOG');os.environ['LEAF_LOG']=str(self.log)
        self.addCleanup(self.reset_env)
    def reset_env(self):
        if self.old is None: os.environ.pop('LEAF_LOG',None)
        else: os.environ['LEAF_LOG']=self.old
    def test_actual_git_and_unchanged_old_snapshot(self):
        rows=history['iterative_replay'](self.root,self.plan,self.folder,2)
        self.assertEqual(rows,[('1.15.0','1.14.0',True,3),('1.14.0','1.13.0',False,11)])
        lines=self.log.read_text().splitlines();self.assertEqual(len(lines),14)
        self.assertEqual(sum('stage-1.14.0' in x for x in lines),3);self.assertEqual(sum('stage-1.13.0' in x for x in lines),11)
        self.assertFalse(list(self.folder.iterdir()));self.assertEqual(diskfix_git(self.root,'status','--porcelain'),'')
    def test_original_recursive_same_leaf_multiset(self):
        history['iterative_replay'](self.root,self.plan,self.folder,2)
        def signatures():
            from collections import Counter
            return Counter(x.split('|',1)[1].split('/n1/',1)[-1] if '/n1/' in x.split('|',1)[1] else x.split('|',1)[1].split('/coordination/',1)[-1] for x in self.log.read_text().splitlines())
        expected=signatures();self.log.unlink()
        oldsnap=self.base/'old-snap';oldsnap.mkdir()
        old_path=self.base/'original/n1/milestones/replay_grade_history.py';old_path.parent.mkdir(parents=True);old_path.write_bytes(DISKFIX_ORIGINAL)
        old=runpy.run_path(str(old_path))
        orig=os.environ.get('GIT_ALTERNATE_OBJECT_DIRECTORIES')
        try:
            suite=old['make_snapshot'](self.root,oldsnap,self.plan,require_git=True)
            old['run_suite'](oldsnap,suite,2)
        finally:
            if orig is None:os.environ.pop('GIT_ALTERNATE_OBJECT_DIRECTORIES',None)
            else:os.environ['GIT_ALTERNATE_OBJECT_DIRECTORIES']=orig
        self.assertEqual(expected,signatures())
    def test_frozen_workflow_mutation(self):
        p=history['archive_file'](self.root/'n1/milestones/history/map_1_14_0','.github/workflows/coordination.yml');p.write_bytes(p.read_bytes()+b'wrong')
        with self.assertRaisesRegex(ValueError,'archive byte mismatch'):history['iterative_replay'](self.root,self.plan,self.folder,2)
        self.assertFalse(self.log.exists())
    def test_missing_recursive_edge(self):
        with self.assertRaisesRegex(ValueError,'unexpected successor'):history['split_historical_suite'](history['SUCCESSOR_SUITE'][1:],'1.14.0')
        with self.assertRaisesRegex(ValueError,'unexpected terminal'):history['split_historical_suite'](history['HISTORICAL_113'][:-1],'1.13.0')
    def test_leaf_failure_propagates(self):
        def run(*a):raise ValueError('injected leaf failure')
        with self.assertRaisesRegex(ValueError,'leaf failure'):history['iterative_replay'](self.root,self.plan,self.folder,2,{'make_snapshot':history['make_snapshot'],'run_suite':run})
        self.assertEqual(len(self.log.read_text().splitlines()),11)
    def test_later_untracked_outer_addition_is_not_historical_input(self):
        def run(snap,suite,jobs):
            history['run_suite'](snap,suite,jobs)
            (self.root/'later-untracked').mkdir()
        rows=history['iterative_replay'](self.root,self.plan,self.folder,2,{'make_snapshot':history['make_snapshot'],'run_suite':run})
        self.assertEqual(len(rows),2)
        self.assertEqual(len(self.log.read_text().splitlines()),14)
    def test_symlink_retarget_rejected(self):
        child=self.folder/'child';child.mkdir();(child/'n1').mkdir();(child/'n1/research').symlink_to(self.root/'n1/research');(child/'README.md').symlink_to(self.root/'n1/research/marker.txt')
        with self.assertRaisesRegex(ValueError,'target changed'):history['direct_external_links'](self.root,child)
    def test_head_retarget_rejected(self):
        child=self.folder/'child';child.mkdir();old=os.environ.get('GIT_ALTERNATE_OBJECT_DIRECTORIES')
        try:
            history['make_snapshot'](self.root,child,self.plan,require_git=True)
            (child/'.git/HEAD').write_text(self.s13['commit']+'\n')
            with self.assertRaisesRegex(ValueError,'HEAD changed'):
                history['direct_git_context'](child,self.plan,self.root/'.git/objects',str(self.root/'.git/objects'))
        finally:
            if old is None:os.environ.pop('GIT_ALTERNATE_OBJECT_DIRECTORIES',None)
            else:os.environ['GIT_ALTERNATE_OBJECT_DIRECTORIES']=old
    def test_historical_runner_mutation_rejected(self):
        child=self.folder/'child';child.mkdir();old=os.environ.get('GIT_ALTERNATE_OBJECT_DIRECTORIES')
        try:
            history['make_snapshot'](self.root,child,self.plan,require_git=True)
            p=child/DISKFIX_RUNNER_REL;p.write_bytes(p.read_bytes()+b'# altered archived program\n')
            with self.assertRaisesRegex(ValueError,'runner archive hash mismatch'):
                history['historical_driver'](child,self.plan)
        finally:
            if old is None:os.environ.pop('GIT_ALTERNATE_OBJECT_DIRECTORIES',None)
            else:os.environ['GIT_ALTERNATE_OBJECT_DIRECTORIES']=old
    def test_source_pin_mutation(self):
        bad=json.loads(json.dumps(self.plan));bad['source_main']['tree']='a'*40
        with self.assertRaisesRegex(ValueError,'source-main tree differs'):history['iterative_replay'](self.root,bad,self.folder,2)

class Map130SkeletonAuthorization(unittest.TestCase):
    def test_unpublished_scientific_authorization_fails_closed(self):
        if engine["AUTH_130"] is None:
            with self.assertRaisesRegex(ValueError, "scientific authorization is pending"):
                engine["plan"](vars(manager), "1.30.0")
            with self.assertRaisesRegex(ValueError, "scientific authorization is pending"):
                runpy.run_path(str(ROOT / "coordination/grade_transition.py"))["validate_transition"](
                    vars(coord), {"map_version": "1.30.0"}, (), {}, candidate=True)
        else:
            self.assertIsNotNone(STAGE130_ARCHIVE, "map activation needs independent archived regression pins")


class Map131SkeletonAuthorization(unittest.TestCase):
    def test_unpublished_scientific_authorization_fails_closed(self):
        if engine["AUTH_131"] is None:
            self.assertFalse(STAGE131_AUTHORIZED)
            with self.assertRaisesRegex(ValueError, "scientific authorization is pending"):
                engine["plan"](vars(manager), "1.31.0")
            with self.assertRaisesRegex(ValueError, "scientific authorization is pending"):
                runpy.run_path(str(ROOT / "coordination/grade_transition.py"))["validate_transition"](
                    vars(coord), {"map_version": "1.31.0"}, (), {}, candidate=True)
        else:
            self.assertTrue(STAGE131_AUTHORIZED)
            self.assertIsNotNone(STAGE131_ARCHIVE)

class Map132SkeletonAuthorization(unittest.TestCase):
    def test_unpublished_scientific_authorization_fails_closed(self):
        if engine["AUTH_132"] is None or engine["AUTH_132_D05"] is None:
            self.assertFalse(STAGE132_AUTHORIZED)
            with self.assertRaisesRegex(ValueError, "scientific authorization is pending"):
                engine["plan"](vars(manager), "1.32.0")
            with self.assertRaisesRegex(ValueError, "scientific authorization is pending"):
                runpy.run_path(str(ROOT / "coordination/grade_transition.py"))["validate_transition"](
                    vars(coord), {"map_version": "1.32.0"}, (), {}, candidate=True)
        else:
            self.assertTrue(STAGE132_AUTHORIZED)
            self.assertIsNotNone(STAGE132_ARCHIVE)

if __name__ == "__main__":
    unittest.main()
