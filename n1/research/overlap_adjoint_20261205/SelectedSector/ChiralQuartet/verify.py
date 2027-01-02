#!/usr/bin/env python3
"""Audit the ChiralQuartet closure, compile exact sources and replay the project kernel."""
from argparse import ArgumentParser
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
INPUT = "411bae0b95fd83398cdd0e8a533461e1d4c5a246"
LEAN = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
MATHLIB = "81a5d257c8e410db227a6665ed08f64fea08e997"
BUILT = "b171827643af36a3204b072d5cbd4173427966b86c09439f17124d664ad85d27"
MANIFEST = "6d2c47de22b70bcfcb65ff1145d00593dc0dbc52c3674a76884e218ae4bb92b4"
LOCAL = "f7dfe3985fc38b0b00f15358ce00e636084f9c030956781db39831853d8717fd"
KERNEL = "bb764c28914758dbf862f28b197682e3a2906b3fe45d915a4ac9c99d9da36643"
ROOTS = (
    "ChiralQuartet.Exact",
)
REPORT = re.compile(
    r"'([^'\s]+(?:'[^\s']*)*)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).hexdigest()


def fingerprint(data):
    return digest(json.dumps(data, sort_keys=True, separators=(",", ":")).encode())


def module_path(module):
    return Path(module.replace(".", "/") + ".lean")


EXTRA_AUDITS = {
    "XuGap.ActualFiniteBerezinU01",
    "XuGap.ActualMicroscopicRowsU01",
    "XuGap.ActualU1AdjointChordU01",
    "XuGap.ActualU1AdmittedPolarityU01",
    "XuGap.ActualU1BlockShiftU01",
    "XuGap.ActualU1FiniteInput",
    "XuGap.ActualU1FiniteWellDefined",
    "XuGap.ActualU1MatrixSpectralU01",
    "XuGap.ActualU1PolarityConvergenceU01",
    "XuGap.ActualU1PolaritySpectralU01",
    "XuGap.ActualU1SignScalarU01",
    "XuGap.ActualU1SourceWellDefinedU01",
    "XuGap.ActualU1WilsonFrameU01",
    "XuGap.ActualU1WilsonGapAlgebraU01",
    "XuGap.ActualU2APShiftPower",
    "XuGap.ActualU2AdmittedSkew",
    "XuGap.ActualU2ChargeOrientation",
    "XuGap.ActualU2DenominatorBridge",
    "XuGap.ActualU2EndpointBridge",
    "XuGap.ActualU2FlatInvertibility",
    "XuGap.ActualU2FlatKinetic",
    "XuGap.ActualU2GWAlgebra",
    "XuGap.ActualU2GaugeMass",
    "XuGap.ActualU2JDet",
    "XuGap.ActualU2OriginalDenominator",
    "XuGap.ActualU2PairPfStandard",
    "XuGap.ActualU2PfaffianBinomial",
    "XuGap.ActualU2PfaffianCongruence",
    "XuGap.ActualU2PfaffianReal",
    "XuGap.ActualU2SpinReality",
    "XuGap.ActualU2VacuumSign",
}


def port(m, raw):
    edits = {
        'XuGap.MassInvertible': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('by field_simp; ring', 'by field_simp'),
        ],
        'IndexTransport.Sign': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Axial': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Diagonal': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Fundamental': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('  dsimp only at h\n', ''),
        ],
        'IndexTransport.Frames': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Integral': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Colours': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('  dsimp only at q\n', ''),
        ],
        'IndexTransport.Transport': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('continuous_const.smul c', 'c.const_smul (1/16:ℂ)'),
            ('continuous_const.smul (continuous_const.sub t)', '(continuous_const.sub t).const_smul (1/2:ℂ)'),
        ],
        'IndexTransport.Boundary': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.ChordPolynomial': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('one_mul,mul_one,add_mul,mul_add,Complex.ofReal_sub', 'one_mul,mul_one,Complex.ofReal_sub'),
        ],
        'WilsonCompare.Intertwine': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Mix': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Phases': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('Matrix.mul_eq_one_comm', 'mul_eq_one_comm'),
        ],
        'WilsonCompare.Chord': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Square': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('smul_mul_assoc,mul_smul_comm,smul_smul]', 'smul_mul_assoc,mul_smul_comm]'),
        ],
        'IndexTransport.Rotate': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Reserve': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Commutator': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Isometry': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Angles': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('continuous_finset_sum', 'continuous_finsetSum'),
            ('continuous_const.smul ((a μ).add (a μ).star)', '((a μ).add (a μ).star).const_smul (1/2:ℂ)'),
            ('continuous_const.smul ((a μ).sub (a μ).star)', '((a μ).sub (a μ).star).const_smul (1/2:ℂ)'),
        ],
        'WilsonCompare.Distance': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Carrier': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Holonomy': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Special': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('Matrix.mul_eq_one_comm', 'mul_eq_one_comm'),
        ],
        'AffineLinks.Radial': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('smul_mul_assoc,mul_smul_comm,smul_smul]', 'smul_mul_assoc,mul_smul_comm]'),
        ],
        'WilsonCompare.Wilson': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexTransport.Spin': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Normalize': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Helicity': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('Algebra.mul_smul_comm,add_mul,mul_add,sub_mul', 'Algebra.mul_smul_comm,add_mul,sub_mul'),
        ],
        'IndexTransport.Identity': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Cost': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Branches': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexFour.Statements': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Ends': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Factor': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexFour.FrameNorm': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexFour.Section': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('end IndexFour\n', "end IndexFour\n#print axioms IndexFour.flat\n#print axioms IndexFour.len\n#print axioms IndexFour.len_flat\n#print axioms IndexFour.sq_nonneg'\n#print axioms IndexFour.len_nonneg\n#print axioms IndexFour.len_sq\n#print axioms IndexFour.flat_add\n#print axioms IndexFour.flat_sub\n#print axioms IndexFour.flat_smul\n#print axioms IndexFour.len_add\n#print axioms IndexFour.len_sub_comm\n#print axioms IndexFour.len_smul\n#print axioms IndexFour.len_zero\n#print axioms IndexFour.len_sum\n#print axioms IndexFour.sq_trace\n#print axioms IndexFour.len_unitary\n#print axioms IndexFour.len_link\n#print axioms IndexFour.len_mul\n#print axioms IndexFour.stretch\n#print axioms IndexFour.pull\n#print axioms IndexFour.weight\n#print axioms IndexFour.base\n#print axioms IndexFour.Patch\n#print axioms IndexFour.Patch.whole\n#print axioms IndexFour.split_same\n#print axioms IndexFour.split_other\n#print axioms IndexFour.Patch.split\n#print axioms IndexFour.Patch.level\n#print axioms IndexFour.Near\n#print axioms IndexFour.Splits\n#print axioms IndexFour.EdgeDecay\n#print axioms IndexFour.LengthKept\n#print axioms IndexFour.Weights\n#print axioms IndexFour.CubeData\n#print axioms IndexFour.Count\n"),
        ],
        'IndexFour.Sums': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('push_neg', 'push Not'),
            ('      simp [placeMap, onSpin, blockShift, Matrix.one_apply, ne]', '      simp [placeMap, onSpin, blockShift, ne]'),
            ('    simp [copies, Matrix.one_apply, ne])', '    simp [copies, ne])'),
        ],
        'WilsonCompare.Increment': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('Matrix.mul_eq_one_comm', 'mul_eq_one_comm'),
        ],
        'IndexFour.InterCore': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('end IndexFour.Inter\n', 'end IndexFour.Inter\n#print axioms IndexFour.Inter.E\n#print axioms IndexFour.Inter.Both\n#print axioms IndexFour.Inter.quat\n#print axioms IndexFour.Inter.mass\n#print axioms IndexFour.Inter.mass_sum\n#print axioms IndexFour.Inter.quat_norm\n#print axioms IndexFour.Inter.quat_cov\n#print axioms IndexFour.Inter.quat_sub\n#print axioms IndexFour.Inter.kronH\n#print axioms IndexFour.Inter.core\n#print axioms IndexFour.Inter.core_sub\n#print axioms IndexFour.Inter.core_norm\n#print axioms IndexFour.Inter.input\n#print axioms IndexFour.Inter.output\n#print axioms IndexFour.Inter.core_cov\n'),
            ('Matrix.one_apply, ', ''),
            ('simp [mul_comm]', 'simp'),
            (', add_neg_cancel', ''),
        ],
        'IndexFour.Edge': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('simp [Complex.mul_re]', 'simp'),
            (', if_pos rfl', ''),
        ],
        'IndexFour.Cube': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'WilsonCompare.Comparison': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Metric': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexFour.InterBasis': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('end IndexFour.Inter\n', 'end IndexFour.Inter\n#print axioms IndexFour.Inter.Triplet\n#print axioms IndexFour.Inter.alt\n#print axioms IndexFour.Inter.alt_cov\n#print axioms IndexFour.Inter.basisMat\n#print axioms IndexFour.Inter.columns\n#print axioms IndexFour.Inter.rotation\n#print axioms IndexFour.Inter.expand\n#print axioms IndexFour.Inter.columns_cov\n#print axioms IndexFour.Inter.columns_norm\n#print axioms IndexFour.Inter.W\n#print axioms IndexFour.Inter.W_norm\n#print axioms IndexFour.Inter.W_cov\n'),
            (' <;> rfl', ''),
        ],
        'SplitIndex.Slots': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('  dsimp only at e', ''),
        ],
        'SplitIndex.Transverse': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Reflection': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Vertical': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Path': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Carry': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexFour.InterColour': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('end IndexFour.Inter\n', 'end IndexFour.Inter\n#print axioms IndexFour.Inter.Src\n#print axioms IndexFour.Inter.Dst\n#print axioms IndexFour.Inter.Out\n#print axioms IndexFour.Inter.changeBasis\n#print axioms IndexFour.Inter.rotated\n#print axioms IndexFour.Inter.change_norm\n#print axioms IndexFour.Inter.change_cov\n#print axioms IndexFour.Inter.splitFour\n#print axioms IndexFour.Inter.splitFive\n#print axioms IndexFour.Inter.srcOrder\n#print axioms IndexFour.Inter.dstOrder\n#print axioms IndexFour.Inter.src_order\n#print axioms IndexFour.Inter.dst_order\n#print axioms IndexFour.Inter.colourMap\n#print axioms IndexFour.Inter.colour_norm\n#print axioms IndexFour.Inter.colour_sub\n#print axioms IndexFour.Inter.colour_cov\n'),
            (', Equiv.refl_apply', ''),
        ],
        'SplitIndex.Diagonal': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Positive': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Transverse': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'IndexFour.Inter': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Stack': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Slide': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'AffineLinks.Budget': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Permutation': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Empty': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Plaquette': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Replace': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('place,if_pos rfl,if_neg', 'place,ite_true,if_neg'),
        ],
        'LatticeLinks.Links': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Allowance': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Axes': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Stop': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Split': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Turn': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('Matrix.mul_eq_one_comm', 'mul_eq_one_comm'),
            ('continuous_const.smul (u.add v)', '(u.add v).const_smul (1/2:ℂ)'),
            ('continuous_const.smul (u.sub v)', '(u.sub v).const_smul (1/2:ℂ)'),
            ('continuous_finset_sum', 'continuous_finsetSum'),
        ],
        'LatticeLinks.Faces': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Hold': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Induction': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Parent': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Rounds': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Children': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Refinement': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Split': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'SplitIndex.Trisect': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Permutation': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Commutators': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Sorting': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Longitudinal': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Transverse': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'LatticeLinks.Tower': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
            ('rw [stream_zero,Sites.level]', 'rw [stream_zero,Sites.level]; rfl'),
        ],
        'LatticeLinks.Support': [
            ('Matrix.L2OpNorm', 'Matrix.Norms.L2Operator'),
        ],
        'XuGap.SlotContraction': [
            ('Function.update_apply,exchange', 'exchange'),
        ],
        'XuGap.HaarSupport': [
            ('simp only [Function.comp_apply,fund_one]', 'change cutoffBump (fundamental 1) * cutoffBump (fundamental 1) ≠ 0\n  rw [fund_one]'),
        ],
        'XuGap.OrderedSlots': [
            ('first,second,Nat.add_assoc', 'first,second,Nat.add_assoc,Fin.val_natAdd'),
        ],
        'XuGap.LinearRows': [
            ('prod_eq_mul_prod_diff_singleton', 'prod_eq_mul_prod_sdiff_singleton_of_mem'),
        ],
        'XuGap.FrameDeterminant': [
            ('Basis.toMatrix_apply', 'Module.Basis.toMatrix_apply'),
            ('Basis.det_apply', 'Module.Basis.det_apply'),
        ],
        'XuGap.KernelRows': [
            ('sum_apply,basisRow', 'Finset.sum_apply,basisRow'),
            ('Matrix.vecMul_smul,cofactor_kernel', 'Matrix.smul_vecMul,cofactor_kernel'),
        ],
        'XuGap.ChargePairs': [
            ('simp only [Fin.val_mk] at hd', 'dsimp only at hd'),
        ],
        'XuGap.SitePacking': [
            ('simp [slotOrder,splitSite,localSlot]', 'apply (slotOrder n).injective\n  rw [Equiv.apply_symm_apply]\n  change finProdFinEquiv (siteOrder n (splitSite n j).1,chargePairs (splitSite n j).2) =\n    finProdFinEquiv (siteOrder n (splitSite n j).1,finProdFinEquiv (localSlot (splitSite n j).2))\n  rw [localSlot,Equiv.apply_symm_apply]'),
        ],
        'XuGap.RadicalRestriction': [
            ('piecewise_eq_of_not_mem', 'piecewise_eq_of_notMem'),
        ],
        'IndexTransport.Ranks': [
            ('only [p, Complex.natCast_re]', 'only [Function.comp_def,p, Complex.natCast_re]'),
        ],
        'XuGap.RealStructure': [
            ('Matrix.one_apply,e,J.flip', 'e,J.flip'),
        ],
        'XuGap.SpinReality': [
            ('show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,', 'Matrix.cons_val_succ,'),
        ],
        'XuGap.RealPolarity': [
            ('exact J.fixed_smul (by simp [map_ofNat])', 'exact J.fixed_smul (by simp)'),
        ],
        'XuGap.HermitianMass': [
            (',show star (1/2:ℂ) = (1/2:ℂ) by norm_num', ''),
            ('simp [map_ofNat]) c)', 'simp) c)'),
            ('simp [map_ofNat]) (J.fixed_smul', 'simp) (J.fixed_smul'),
        ],
        'XuGap.FreeShifts': [
            ('open scoped Matrix', 'open scoped Fin.CommRing Matrix'),
        ],
        'XuGap.Antiperiodic': [
            ('open scoped Matrix', 'open scoped Fin.CommRing Matrix'),
            ('smul_mulVec_assoc', 'smul_mulVec'),
        ],
        'XuGap.EquationUnits': [
            ('eqDual,Matrix.vecMul_smul', 'eqDual,Matrix.smul_vecMul'),
        ],
        'XuGap.FreeOverlap': [
            ('smul_mulVec_assoc', 'smul_mulVec'),
            ('Matrix.star_mul', 'star_mul'),
        ],
        'XuGap.ChiralCount': [
            ('smul_mulVec_assoc', 'smul_mulVec'),
        ],
        'XuGap.PhysicalModes': [
            ('simpa only [orderedMatrix,Equiv.symm_apply_apply] using h', 'simpa only [orderedMatrix,Equiv.symm_apply_apply,Matrix.transpose_apply,Matrix.neg_apply] using h'),
        ],
        'IndexFour.Weight': [
            (', Complex.star_def, mul_comm', ''),
            ('Matrix.one_apply, ', ''),
            ('    split <;> simp [IsQuat, Matrix.one_apply]', '    split <;> simp [IsQuat]'),
        ],
        'IndexFour.PairProof': [
            ('simp [Fintype.card_fun]', 'simp'),
        ],
        'ActualOldNativeLiteralT0RawGeometry432': [
            ('import ActualOldNativeRawPhysicalMeanEndpoints432', 'import ActualOldNativeRawSharedSiteGeometry432'),
            ('#print Step17Source.Occupied.Marked.actualOldNativeLiteralT0RawGeometry432\n', ''),
            (' XuGap.ActualPhysicalFlatSymbolEntry851', ''),
        ],
        'ActualOldNativeRawSharedSiteGeometry432': [
            ('end Step17Source.Occupied.Marked', 'end Step17Source.Occupied.Marked\n#print axioms Step17Source.Occupied.Marked.actualOldRawPatchUnit432\n#print axioms Step17Source.Occupied.Marked.ActualOldRawPatchEdge432\n#print axioms Step17Source.Occupied.Marked.ActualOldRawPatchFace432\n#print axioms Step17Source.Occupied.Marked.actualOldRawPatchEdgeFintype432\n#print axioms Step17Source.Occupied.Marked.actualOldRawPatchFaceFintype432\n#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedSiteGeometry432\n'),
        ],
        'ActualOldSharedProtectedSiteGeometryCoreUnified432': [
            ('end Step17Source.Occupied.HardTwo', 'end Step17Source.Occupied.HardTwo\n#print axioms Step17Source.Occupied.HardTwo.ActualFirstSharedProtectedSiteTable432\n#print axioms Step17Source.Occupied.HardTwo.actualFirstSharedSiteBondRecord432\n'),
        ],
        'ActualProtectedRecordGeometryCore432': [
            ('end Step17Source.Occupied.HardTwo', 'end Step17Source.Occupied.HardTwo\n#print axioms XuGap.ActualFrameCompletedProjector851.FrameSlot\n#print axioms XuGap.ActualFrameCompletedProjector851.FrameVec\n#print axioms Step17Source.Occupied.HardTwo.ActualFramePairRoutes\n#print axioms Step17Source.Occupied.HardTwo.actualOrderedLiftSame\n#print axioms Step17Source.Occupied.HardTwo.actualEditEnd\n#print axioms Step17Source.Occupied.HardTwo.actualChainEnd\n#print axioms Step17Source.Occupied.HardTwo.actualPaddingEnd\n#print axioms Step17Source.Occupied.HardTwo.actualSameLiftEnd\n#print axioms Step17Source.Occupied.HardTwo.actualOrderedRouteEndpoint\n#print axioms Step17Source.Occupied.HardTwo.actualOrderedRelativeEndpoint\n#print axioms Step17Source.Occupied.HardTwo.actualOrderedFrameTable\n#print axioms Step17Source.Occupied.HardTwo.actualAllOrderPreliminaryReads\n#print axioms Step17Source.Occupied.HardTwo.actualAllOrderPairReads\n#print axioms Step17Source.Occupied.HardTwo.ActualFirstProtectedBondRecord432\n'),
        ],
        'ActualFirstVariableBox432': [
            ('ActualFirstVariableOffsetChoice,Fintype.card_fun,pow_mul', 'ActualFirstVariableOffsetChoice,pow_mul'),
        ],
        'ActualOldNativePatchAllRouteLength432': [
            ('simp <;> omega', 'simp; omega'),
        ],
        'ActualHardTwoDiagonalHistorySymbol432': [
            ('field_simp [hLc] <;> ring', 'field_simp [hLc]'),
            ('actualRegularHsymbol,Matrix.diagonal_apply,Matrix.one_apply,hij,he', 'actualRegularHsymbol,Matrix.one_apply,hij,he'),
            ('histLine_zero] <;>\n      field_simp [hLc]', 'histLine_zero]\n    field_simp [hLc]'),
        ],
        'ActualOldNativeLiteralCenteredT0432': [
            ('by simp [nsmul_eq_mul]', 'by simp'),
        ],
        'ActualOldNativeRawReverseLikelihoodKeys432': [
            ('import OriginalActualReplicaPlaquetteRebound851', 'import ActualOldNativeFineCenterCore432'),
            ('theorem actualOldNativeRawReverseLikelihoodKeyRead432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawReverseLikelihoodKeyRead432'),
            ('theorem actualOldNativeRawLikelihoodKeyProductEligible432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawLikelihoodKeyProductEligible432'),
            ('theorem actualOldNativeRawLikelihoodKeyFullProductEligible432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawLikelihoodKeyFullProductEligible432'),
        ],
        'OriginalActualNativeCenteredSiteCore851': [
            ('import OriginalActualNativeCanonicalLiftPath851', 'import OriginalActualNativeCanonicalLiftPath851\nimport OriginalActualNativeFaceSelectorBall851'),
            ('namespace XuGap.ActualNativeFaceSelectorBall851\nabbrev Site (n:ℕ):=Fin 4→ZMod n\nend XuGap.ActualNativeFaceSelectorBall851\n', ''),
        ],
        'ActualOldUncutPhysicalCellEquivCore432': [
            ('coord,Fin.ext_iff,Nat.mod_eq_of_lt', 'coord,Nat.mod_eq_of_lt'),
            ('toNativeSite,coord,ZMod.natCast_zmod_val', 'toNativeSite,coord'),
        ],
        'ActualOldNativeRawTaggedPredictorCore432': [
            ('theorem rawRootedMinRoot432', 'omit [NeZero m] [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem rawRootedMinRoot432'),
            ('theorem rawRootedMinCost432', 'omit [NeZero m] [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem rawRootedMinCost432'),
            ('theorem rawAxialRoot432', 'omit [NeZero m] [Fintype Patch] [Fintype Order] [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem rawAxialRoot432'),
            ('theorem rawBondWeightUnit432', 'omit [NeZero n] [NeZero m] [Fintype Patch] [Fintype Order] [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Fintype Edge] [Fintype Face] in\ntheorem rawBondWeightUnit432'),
            ('theorem rawBondWeightNonneg432', 'omit [NeZero n] [NeZero m] [Fintype Patch] [Fintype Order] [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem rawBondWeightNonneg432'),
            ('theorem rawBondOKNonzero432', 'omit [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem rawBondOKNonzero432'),
            ('theorem rawSelectedFrameRoot432', 'omit [NeZero m] [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem rawSelectedFrameRoot432'),
            ('/-- Half the literal squared chord', 'omit [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Fintype Edge] [Fintype Face] in\n/-- Half the literal squared chord'),
            ('theorem rawBondCostAtMean432', 'omit [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Fintype Edge] [Fintype Face] in\ntheorem rawBondCostAtMean432'),
            ('theorem rawBondOKActualCost432', 'omit [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Fintype Edge] [Fintype Face] in\ntheorem rawBondOKActualCost432'),
        ],
        'ActualOldNativeCenteredForestCoordinateCore432': [
            ('Fin.val_add,Fin.val_one,ZMod.natCast_mod', 'Fin.val_add,ZMod.natCast_mod'),
            ('signedNet,h,List.count_cons', 'signedNet,h'),
            ('theorem actualOldNativeParentCoord432', 'omit [NeZero n] in\ntheorem actualOldNativeParentCoord432'),
            ('simp [signedNet,h] <;> push_cast <;> ring', 'simp [signedNet,h] <;> ring'),
            ('/-- Exact modular identity of genuine native old centered parent', 'omit [NeZero n] in\n/-- Exact modular identity of genuine native old centered parent'),
            ('by_cases h:i=j <;> simp [signedNet,h] <;> ring', 'by_cases h:i=j <;> simp [signedNet,h]\n      ring'),
        ],
        'ActualOldNativeRawReverseLikelihood432': [
            ('theorem actualOldNativeRawSiteLikelihoodFallback432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawSiteLikelihoodFallback432'),
            ('theorem actualOldNativeRawSiteLikelihoodMin432', 'omit [Nonempty Order] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawSiteLikelihoodMin432'),
            ('theorem actualOldNativeRawBondLikelihoodMin432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty Box] in\ntheorem actualOldNativeRawBondLikelihoodMin432'),
            ('theorem actualOldNativeRawSiteLikelihoodWeight432', 'omit [Nonempty Order] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawSiteLikelihoodWeight432'),
            ('theorem actualOldNativeRawBondLikelihoodWeight432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty Box] in\ntheorem actualOldNativeRawBondLikelihoodWeight432'),
            ('theorem actualOldNativeRawSiteLikelihoodNonzeroEligible432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawSiteLikelihoodNonzeroEligible432'),
            ('/-- If the actual retained owner REQUIRED product is nonzero, every', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\n/-- If the actual retained owner REQUIRED product is nonzero, every'),
            ('/-- Full genuine original site/bond likelihood product gives global', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\n/-- Full genuine original site/bond likelihood product gives global'),
        ],
        'ActualOldNativeRawReverseLikelihoodLaw432': [
            ('theorem actualOldNativeRawSiteBranchWeightNonneg432', 'omit [NeZero m] [Fintype Patch] [Fintype Order] [Nonempty Order] [Nonempty TagA] [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] in\ntheorem actualOldNativeRawSiteBranchWeightNonneg432'),
            ('theorem actualOldNativeRawSiteBranchWeightUnit432', 'omit [NeZero m] [Fintype Patch] [Fintype Order] [Nonempty Order] [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] in\ntheorem actualOldNativeRawSiteBranchWeightUnit432'),
            ('theorem actualOldNativeRawBondBranchWeightNonneg432', 'omit [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] [Fintype Edge] [Fintype Face] in\ntheorem actualOldNativeRawBondBranchWeightNonneg432'),
            ('theorem actualOldNativeRawBondBranchWeightUnit432', 'omit [Nonempty Order] [Fintype TagA] [Nonempty TagA] [Fintype Edge] [Fintype Face] in\ntheorem actualOldNativeRawBondBranchWeightUnit432'),
            ('theorem actualOldNativeRawLikelihoodKeyComplexProductEligible432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawLikelihoodKeyComplexProductEligible432'),
            ('theorem actualOldNativeRawLikelihoodKeyFullComplexProductEligible432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawLikelihoodKeyFullComplexProductEligible432'),
        ],
        'ActualOldNativeRawJointTagWeight432': [
            ('theorem actualOldNativeRawJointTagWeightNonneg432', 'omit [Nonempty Order] [Nonempty TagA] [Nonempty TagB] [Nonempty Box] in\ntheorem actualOldNativeRawJointTagWeightNonneg432'),
            ('theorem actualOldNativeRawJointTagWeightUnit432', 'omit [Nonempty Order] in\ntheorem actualOldNativeRawJointTagWeightUnit432'),
            ('theorem actualOldNativeRawJointTagRelativeFactor432', 'omit [Nonempty Order] [Nonempty Box] in\ntheorem actualOldNativeRawJointTagRelativeFactor432'),
        ],
        'XuGap.ActualMicroscopicRowsU01': [
            ('      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,\n', ''),
        ],
        'XuGap.ActualU1AdjointChordU01': [
            ('Matrix.trace_one,Matrix.trace_conjTranspose,', 'Matrix.trace_one,'),
            ('Complex.sub_re,Complex.conj_re,', 'Complex.sub_re,'),
        ],
        'XuGap.ActualU1BlockShiftU01': [
            ('Matrix.toEuclideanLin_apply', 'Matrix.toLpLin_apply'),
        ],
        'XuGap.ActualU1WilsonGapAlgebraU01': [
            ('W.diff_skew,mul_neg,neg_mul,', 'W.diff_skew,mul_neg,'),
            ('B,star_smul,star_mul,star_star,', 'B,star_smul,star_mul,'),
        ],
        'XuGap.ActualU2PfaffianCongruence': [
            ('Function.update_apply,LinearMap.add_apply', 'LinearMap.add_apply'),
            ('Function.update_apply,LinearMap.smul_apply', 'LinearMap.smul_apply'),
        ],
        'XuGap.ActualU1WilsonFrameU01': [
            ('Matrix.kronecker,Matrix.kroneckerMap', 'Matrix.kroneckerMap'),
            ('show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ', 'Matrix.cons_val_succ'),
        ],
        'XuGap.ActualU2SpinReality': [
            ('show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ', 'Matrix.cons_val_succ'),
            ('spinSeam,Complex.conj_ofReal', 'spinSeam'),
        ],
        'XuGap.ActualU2PairPfStandard': [
            ('simp [Fin.prod_univ_two,Int.units_mul_self]', 'simp'),
            ('pairMatrix,hh,sign_swap,', 'pairMatrix,hh,'),
            ('push_neg at h', 'push Not at h'),
        ],
        'XuGap.ActualU2GWAlgebra': [
            ('Matrix.star_eq_conjTranspose,hij,eq_comm', 'hij,eq_comm'),
            ('mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul]', 'mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one]'),
            ('mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]', 'mul_smul_comm,smul_mul_assoc,mul_add,add_mul,one_mul,mul_one]'),
            ('actual_chir_sq,one_mul,mul_one,', 'actual_chir_sq,one_mul,'),
            ('actual_chir_sq,one_mul,\n    actual_polarity_square β U h]\n  module\n\ntheorem actual_overlap_normal', 'actual_chir_sq,one_mul,mul_one,\n    actual_polarity_square β U h]\n  module\n\ntheorem actual_overlap_normal'),
            ('  abel\n', '  abel_nf\n'),
        ],
        'XuGap.ActualU2ChargeOrientation': [
            ('show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ', 'Matrix.cons_val_succ'),
            ('slotOrder,localPairPerm,Equiv.permCongr_apply', 'slotOrder,localPairPerm'),
            ('Equiv.prodAssoc_apply,Equiv.refl_apply,charge,liftSpin', 'Equiv.prodAssoc_apply,charge,liftSpin'),
        ],
        'XuGap.ActualU2JDet': [
            ('Matrix.kronecker,Matrix.kroneckerMap', 'Matrix.kroneckerMap'),
        ],
        'XuGap.ActualU2GaugeMass': [
            ('simp [Fin.sum_univ_two,Matrix.one_apply]', 'simp'),
        ],
        'XuGap.ActualU2APShiftPower': [
            ("Fin.val_add, Fin.val_natCast, Fin.val_one'", 'Fin.val_add, Fin.val_natCast'),
            ('  change shiftFiber (identityConfig n) μ x = spinSeam x μ • (1:FiberM)\n', ''),
            ('simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]', 'simp [smul_smul,mul_comm]'),
        ],
        'XuGap.ActualU2FlatKinetic': [
            ('simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]', 'simp [smul_smul,mul_comm]'),
            ('add_mul,mul_add,mul_neg,neg_mul,neg_neg]', 'add_mul,mul_add,mul_neg,neg_mul]'),
        ],
        'XuGap.ActualU2VacuumSign': [
            ('starRingEnd_apply,Complex.conj_ofReal, mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,\n    mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul', 'mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,\n    mul_assoc,actual_chir_sq'),
        ],
        'XuGap.ActualU2FlatInvertibility': [
            ('smul_mul_assoc,mul_smul_comm,one_mul,smul_smul', 'smul_mul_assoc,one_mul,smul_smul'),
        ],
        'B7ActualOldOrderedWordGaugeSelectedColumns432': [
            ('not_forall,Classical.not_imp', 'not_forall'),
        ],
        'B7ActualOldOriginalPolarityGaugeConjugation432': [
            ("map_smul' c A:=by simp [mul_smul_comm,smul_mul_assoc]", "map_smul' c A:=by simp"),
        ],
        'B7ActualOldPhysicalColorGaugeDet432': [
            ('simp [adMatrix,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]', 'simp [adMatrix]'),
        ],
        'XuGap.ActualU1GaugeContinuityU01': [
            ('import Mathlib.Analysis.Complex.Basic', 'import Mathlib.Analysis.Complex.Basic\nimport Mathlib.Analysis.Normed.Module.FiniteDimension'),
            ('simpa [collar] using continuous_parametric_integral_of_continuous', 'unfold collar\n  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous'),
            ('  apply continuous_finset_prod\n  intro x _\n  apply continuous_finset_prod\n  intro μ _\n  apply continuous_finset_prod', '  apply continuous_finsetProd\n  intro x _\n  apply continuous_finsetProd\n  intro μ _\n  apply continuous_finsetProd'),
            ('by unfold Mat2 Matrix; infer_instance', 'inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))'),
        ],
        'B7ActualOldPhysicalColorGaugeOrthogonal432': [
            ('if_pos hh,if_pos hj,Matrix.star_apply', 'if_pos hh,if_pos hj'),
        ],
        'B7ActualOldPhysicalShiftFullGauge432': [
            ('adjoint_mul,mul_smul_comm,smul_mul_assoc,mul_assoc', 'adjoint_mul,mul_assoc'),
        ],
        'B7ActualOldPhysicalGaugeSpinCommute432': [
            ('groupMatrix_apply,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] <;> split_ifs', 'groupMatrix_apply,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kroneckerMap,Matrix.one_apply]\n  split_ifs'),
            ('liftSpin,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply] <;> split_ifs', 'liftSpin,Matrix.reindex_apply,Matrix.blockDiagonal_apply,siteSlotReindex,\n    Matrix.kroneckerMap,Matrix.one_apply]\n  split_ifs'),
        ],
        "ActualSelectedRatioOccurrence432": [
            ('variable {G I : Type*}', 'variable {G I : Type}'),
            ('variable {G I Γ : Type*}', 'variable {G I Γ : Type}'),
            ('cases q <;> decide', 'cases q <;> simp [ratioEndpoints]'),
            ('  have hs:=Real.sq_sqrt (norm_nonneg (ratioCoefficient A O source β g loc q))\n', ''),
            ('    rw [mul_assoc]\n', ''),
            ('simp [Matrix.add_mul,Matrix.one_mul]', 'simp [Matrix.add_mul]'),
            ("rw [pow_succ',Matrix.neg_mul,neg_neg]", "rw [pow_succ' (-E) (k+1),Matrix.neg_mul,neg_neg]"),
            ('theorem actualRatioEndpointCount', 'omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in\ntheorem actualRatioEndpointCount'),
            ('theorem actualRatioExponent_bound', 'omit [Fintype I] [DecidableEq I] in\ntheorem actualRatioExponent_bound'),
            ('theorem selectedRatioF0_bound', 'omit [Fintype Γ] in\ntheorem selectedRatioF0_bound'),
            ('theorem selectedRatioRho_bound', 'omit [Fintype I] in\ntheorem selectedRatioRho_bound'),
            ('theorem selectedRatioCoordinateSmall', 'omit [Fintype I] in\ntheorem selectedRatioCoordinateSmall'),
            ('theorem selectedRatioEndpointMass', 'omit [Fintype G] [DecidableEq G] in\ntheorem selectedRatioEndpointMass'),
            ('simpa [selectedRatioRho]', 'simpa [selectedRatioRho, show (16:ℝ)*2=32 by norm_num]'),
        ],
        "OriginalActualNativeFlatPatchGap851": [
            ("  change |a e|≤|Q|+C*Real.sqrt (curlEnergy a P)\n", ""),
            ("add_le_add_right (abs_add_le _ _) _", "add_le_add (abs_add_le _ _) le_rfl"),
            ("add_le_add_left ht _", "add_le_add le_rfl ht"),
        ],
        "OriginalActualNativeAxialWitnessGenerator851": [
            ("open scoped BigOperators", "open scoped BigOperators Fin.CommRing"),
            ("simp [advance,add_assoc,add_comm,add_left_comm]", "simp [advance,add_comm,add_left_comm]"),
            ("simp [add_comm]", "simp"),
        ]
    }
    for before, after in edits.get(m, []):
        repeat_counts = {
            ('IndexFour.Inter', 'Matrix.L2OpNorm'): 2,
            ('IndexTransport.Phases', 'Matrix.mul_eq_one_comm'): 2,
            ('SplitIndex.Replace', 'place,if_pos rfl,if_neg'): 2,
            ('XuGap.SlotContraction', 'Function.update_apply,exchange'): 3,
            ('XuGap.SpinReality', 'show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,'): 2,
            ('ActualOldNativePatchAllRouteLength432', 'simp <;> omega'): 2,
            ('ActualOldNativeCenteredForestCoordinateCore432', 'signedNet,h,List.count_cons'): 2,
            ('ActualOldNativeCenteredForestCoordinateCore432', 'simp [signedNet,h] <;> push_cast <;> ring'): 2,
            ('ActualOldNativeCenteredForestCoordinateCore432', 'by_cases h:i=j <;> simp [signedNet,h] <;> ring'): 2,
            ('XuGap.ActualU1WilsonFrameU01', 'Matrix.kronecker,Matrix.kroneckerMap'): 6,
            ('XuGap.ActualU1WilsonFrameU01', 'show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ'): 4,
            ('XuGap.ActualU2GWAlgebra', 'mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]'): 3,
            ('XuGap.ActualU2GWAlgebra', 'actual_chir_sq,one_mul,mul_one,'): 3,
            ('XuGap.ActualU2JDet', 'Matrix.kronecker,Matrix.kroneckerMap'): 2,
            ('XuGap.ActualU2SpinReality', 'show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ'): 3,
        }
        expected = repeat_counts.get((m, before), 4 if before.startswith("simp [advance,") else 1)
        if raw.count(before.encode()) != expected:
            raise ValueError("port mismatch " + m)
        raw = raw.replace(before.encode(), after.encode())
    # Ward calibration's 4.32 transcription has no print directives.
    # Append all public theorem/lemma reports, including those in subnamespaces.
    if m in EXTRA_AUDITS:
        names, namespaces = [], []
        for line in re.sub(r"/-.*?-/|--[^\n]*", " ", raw.decode(), flags=re.S).splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            if line.startswith("end "):
                check(namespaces.pop() == line.split()[1], "namespace: " + line)
            match = re.match(r"^(?:@\[simp\] )?(?:lemma|theorem) ([^\s(:{]+)", line)
            if match:
                names.append(".".join([*namespaces, match[1]]))
        check(names and not namespaces and b"#print axioms" not in raw, "public queries " + m)
        raw += ("\n" + "".join(f"#print axioms {n}\n" for n in names)).encode()
    return raw


def sources():
    table = (HERE / "sources.tsv").read_bytes()
    check(digest(table) == MANIFEST, "upstream source table")
    rows = [line.split("\t") for line in table.decode().splitlines()]
    check(rows == sorted(rows) and len({m for m, _, _ in rows}) == len(rows), "source order")
    query = "".join(f"{INPUT}:{path}\n" for _, path, _ in rows).encode()
    batch = subprocess.check_output(["git", "cat-file", "--batch"], input=query, cwd=ROOT)
    pos, texts = 0, {}
    for m, path, pin in rows:
        end = batch.index(b"\n", pos)
        _, kind, size = batch[pos:end].split()
        pos = end + 1
        buf = batch[pos:pos + int(size)]
        pos += int(size) + 1
        f = ROOT / path
        check(kind == b"blob" and digest(buf) == pin and not f.is_symlink() and
              f.read_bytes() == buf, path)
        texts[m] = port(m, buf)
    check(pos == len(batch), "unconsumed Git output")
    check(fingerprint({m: digest(b) for m, b in texts.items()}) == BUILT, "compiled upstream files")
    local = {}
    for f in sorted(HERE.glob("*.lean")):
        check(not f.is_symlink() and re.fullmatch(r"[A-Z][A-Za-z0-9]*", f.stem), f.name)
        name = "ChiralQuartet." + f.stem
        check(name not in texts, "local shadow " + name)
        texts[name] = f.read_bytes()
        local[name] = digest(texts[name])
    print("Local", len(local), fingerprint(local))
    check(fingerprint(local) == LOCAL, "local proof digest")
    deps, libraries, queries = {}, set(), {}
    for m, buf in texts.items():
        text = re.sub(r"/-.*?-/|--[^\n]*", " ", buf.decode(), flags=re.S)
        deps[m] = []
        for imp in re.findall(r"^import (.+)$", text, re.M):
            if imp.startswith("Mathlib."):
                libraries.add(imp)
            else:
                check(imp in texts, "missing import " + imp)
                deps[m].append(imp)
        check(not re.search(r"\b(?:axiom|sorry|sorryAx|admit|unsafe|partial|native_decide)\b", text), m)
        # Some upstream queries occur inside their namespace.
        scope = ""
        queries[m] = []
        for line in text.splitlines():
            if line.startswith("namespace "):
                scope = line.split()[1] + "."
            if line.startswith("#print axioms "):
                name = line.split()[2]
                queries[m].append(name if name.startswith(("XuGap.", "Step17Source.", "IndexTransport.", "IndexFour.", "AffineLinks.", "WilsonCompare.", "SplitIndex.", "LatticeLinks.", scope)) else scope + name)
        check(queries[m], "no queries in " + m)
        if m in local:
            check(re.findall(r"^namespace (.*)$", text, re.M) == ["XuGap.ChiralQuartet"], m)
            check(not re.search(r"^(?:#(?!print axioms )|set_option|attribute|opaque|macro|syntax|elab)", text, re.M), m)
            defs = re.findall(r"^(?:theorem|lemma|def|abbrev|structure|inductive|instance) (\S+)", text, re.M)
            check(queries[m] == ["XuGap.ChiralQuartet." + d for d in defs], "named coverage " + m)
    order = list(TopologicalSorter(deps).static_order())
    check(sorted(set(texts).difference(*deps.values())) == list(ROOTS), "root closure")
    names = [n for m in order for n in queries[m]]
    check(len(names) == len(set(names)), "duplicate named report")
    check(digest((HERE / "kernel.lean.in").read_bytes()) == KERNEL, "replay driver")
    print("Sources", len(rows), "upstream,", len(local), "local,", len(libraries), "library imports")
    print("Reports", len(names), "including", sum(len(queries[m]) for m in local), "local")
    return texts, order, sorted(libraries), queries, names


def reports(buf, expected, title):
    result, end = {}, 0
    for match in REPORT.finditer(buf):
        check(not buf[end:match.start()].strip(), "extra output " + title)
        name, group = match.groups()
        axioms = sorted(a.strip() for a in group.split(",")) if group else []
        check(set(axioms) <= ALLOWED and name not in result, "unexpected axiom or duplicate " + name)
        result[name] = axioms
        end = match.end()
    check(not buf[end:].strip() and list(result) == expected, "incorrect output " + title)
    return result


def invoke(stage, env, cmd, log):
    with log.open("w") as stream:
        result = subprocess.run(cmd, cwd=stage, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text()[-3000:])
        raise RuntimeError(f"exit {result.returncode}, see {log}")
    return log.read_text()


def audit(stage, args, inputs):
    texts, order, libs, queries, names = inputs
    lean = args.lean.resolve(strict=True)
    packages = args.project.resolve(strict=True) / ".lake/packages"
    check(subprocess.check_output([lean, "--githash"], text=True).strip() == LEAN, "Lean version")
    mathlib = packages / "mathlib"
    check(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib,
                                  text=True).strip() == MATHLIB, "Mathlib revision")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "Mathlib", "Mathlib.lean"],
                   cwd=mathlib, check=True)
    roots = [p for p in sorted(packages.glob("*/.lake/build/lib/lean")) if p.is_dir()]
    check(mathlib / ".lake/build/lib/lean" in roots, "missing Mathlib build")
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(lean.parent.parent),
               PATH=os.pathsep.join([str(lean.parent), os.environ["PATH"]]),
               LEAN_PATH=os.pathsep.join(map(str, [stage, *roots])))
    cmd = [lean, "-j1", "--trust=0", "-DwarningAsError=true", f"--root={stage}"]
    logs = stage / "reports"
    if args.out:
        stage.mkdir(parents=True, exist_ok=False)
        logs.mkdir()
    allowed = {module_path(m).with_suffix(".olean") for m in order}
    check(all(f.relative_to(stage) in allowed for f in stage.rglob("*.olean")), "extra object file")
    results = {}
    for index, m in enumerate(order):
        f = stage / module_path(m)
        obj = f.with_suffix(".olean")
        log = logs / (m + ".log")
        if args.out:
            f.parent.mkdir(exist_ok=True, parents=True)
            f.write_bytes(texts[m])
            print(index + 1, "/", len(order), m, flush=True)
            invoke(stage, env, [*cmd, "-o", obj, f], log)
        check(f.read_bytes() == texts[m] and obj.is_file(), m)
        results.update(reports(log.read_text(), queries[m], m))
    print("Individual", len(results), fingerprint(results), flush=True)
    joint = stage / "CheckAll.lean"
    joint.write_text("".join(f"import {m}\n" for m in ROOTS) +
                     "".join(f"#print axioms {n}\n" for n in names))
    buf = invoke(stage, env, [*cmd, joint], logs / "CheckAll.log")
    check(reports(buf, names, "joint") == results, "joint reading mismatch")
    print("Joint", len(results), fingerprint(results), flush=True)
    for filename, data in [("libraries", libs), ("modules", order), ("roots", names)]:
        (stage / (filename + ".txt")).write_text("".join(it + "\n" for it in data))
    driver = stage / "Kernel.lean"
    driver.write_bytes((HERE / "kernel.lean.in").read_bytes())
    out = invoke(stage, env, [*cmd, "--run", driver], logs / "Kernel.log")
    check(re.fullmatch(rf"Replayed {len(order)} modules, \d+ constants, {len(names)} named roots, "
                       r"skipped \d+ compiler-generated partial recursors\.\s*", out), "kernel replay")
    print(out.strip())


def main():
    ap = ArgumentParser(description=__doc__)
    choice = ap.add_mutually_exclusive_group(required=True)
    choice.add_argument("--sources-only", action="store_true")
    choice.add_argument("--out", type=Path, help="create empty private build directory")
    choice.add_argument("--audit-stage", type=Path, help="reuse one's own individual compilations")
    ap.add_argument("--lean", type=Path, help="Lean 4.32.0 executable")
    ap.add_argument("--project", type=Path, help="populated pinned Mathlib project")
    args = ap.parse_args()
    inputs = sources()
    if not args.sources_only:
        if not args.lean or not args.project:
            ap.error("a build requires --lean and --project")
        stage = (args.out or args.audit_stage).resolve()
        check(stage != ROOT and ROOT not in stage.parents, "place build outside checkout")
        audit(stage, args, inputs)


if __name__ == "__main__":
    main()
