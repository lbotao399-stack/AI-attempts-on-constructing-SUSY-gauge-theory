"""Verify a completed two-field receipt and optionally refactor its archived integers."""
import argparse
import base64
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import tempfile
import zlib
import numpy as np
from certify_inertia import build_lib, orient
from curvature_bound import curvature_bound


def read(path, refactor=False):
    if not __debug__:
        raise RuntimeError("Run the receipt checker with Python assertions enabled")
    states = {810019: {}, 810011: {}}
    if path.name.endswith('.gz'):
        import gzip
        data = gzip.decompress(path.read_bytes())
    else:
        data = path.read_bytes()
    for line in data.splitlines():
        raw, crc = line.rsplit(b' ', 1)
        if zlib.crc32(raw) != int(crc):raise ValueError('Incorrect CRC32')
        row = json.loads(raw)
        state = states[row['seed']]
        kind = row['kind']
        if kind == 'field_chunk':
            target = state.setdefault(row['storage'],bytearray())
            if len(target)!=row['offset']:raise ValueError('Nonconsecutive field chunks')
            target.extend(base64.b64decode(row['payload'],validate=True))
        elif kind == 'factor':
            state.setdefault('factors',[]).append(row)
        elif kind in ('input','certificate') and kind not in state:
            state[kind]=row
        else:
            raise ValueError(row)
    result=[]
    with tempfile.TemporaryDirectory() as scratch:
        lib = build_lib(Path(scratch)/'product_bound.so') if refactor else None
        for seed,state in states.items():
            inp=state['input']; cert=state['certificate']; mass=Fraction(-6 if seed==810019 else -7,8)
            assert inp['shape']==[1296,4,4] and inp['beta']==8 and inp['pure_sweeps']==256
            assert Fraction(inp['mass'])==Fraction(cert['mass'])==mass
            fields=[]
            for typename,storage,dtype in [('float64','f64','<f8'),('int32','i32','<i4')]:
                raw=zlib.decompress(state[storage]); info=inp[typename]
                assert hashlib.sha256(raw).hexdigest()==info['sha256'] and len(raw)==info['byte_length']
                assert len(state[storage])==info['compressed_bytes']
                fields.append(np.frombuffer(raw,dtype=dtype).reshape(1296,4,4))
            u,p=fields
            assert np.isfinite(u).all() and np.max(np.abs(u))<2 and np.min(np.max(np.abs(u),axis=-1))>=7/16
            assert np.array_equal(np.rint(u*(1<<27)),p)
            assert cert['integer_quaternion_sha256']==inp['int32']['sha256']
            assert cert['N']==6 and cert['dimension']==7776 and cert['color_bits']==25
            shift=Fraction(1,4096); eta=Fraction(84,1<<25)
            assert Fraction(cert['shift'])==shift and Fraction(cert['physical_matrix_error'])==eta
            factors=state['factors']; assert len(factors)==2
            margins=[]
            for tag,f,s in zip(('lower','upper'),factors,(-shift,shift)):
                assert Fraction(f['shift'])==s and all(f[k]==v for k,v in cert[tag].items())
                n=7776; lnorm=Fraction(f['norm_L_upper']); mnorm=Fraction(f['norm_LD_upper']); dnorm=Fraction(f['norm_D_upper'])
                def gamma(i):return Fraction(i,(1<<53)-i)
                err=4*n*Fraction(f['max_component_residual'])+4*gamma(16*n+64)*mnorm*lnorm+4*gamma(32)*lnorm**2*dnorm
                units=math.ceil(err*(1<<40));assert units==f['error_upper_units_2m40']
                margins.append(shift-eta-Fraction(units,1<<40))
            count=cert['negative'];margin=min(margins)
            assert all(f['negative']==count for f in factors) and (count-3888)%4==2 and cert['sign']==-1
            assert cert['certified'] and cert['normalized_sample_certified'] and Fraction(cert['margin'])==margin
            assert margin>Fraction(cert['sample_error'])==Fraction(1,1<<17)
            if refactor:
                new=orient(p,6,mass,25,shift,lib,sample_error=Fraction(1,1<<17))
                assert new['normalized_sample_certified'] and new['negative']==count
            # The certified margin absorbs both changes throughout this box.
            radius=Fraction(1,1<<20); width=Fraction(1,1<<16)
            gap=margin-64*radius-(2*(4+mass)+width)*width
            assert gap>Fraction(1,1<<14)
            geometry=curvature_bound(p,6)
            assert Fraction(geometry['wilson_accretivity_lower'])-8*radius>Fraction(1,64)
            price=math.ceil(Fraction(geometry['wilson_action_upper'])+4*7776*radius)
            result.append(dict(seed=seed,mass=str(mass),negative=count,sign=-1,margin=str(margin),
                               field_sha256=inp['int32']['sha256'],float64_sha256=inp['float64']['sha256'],
                               link_chord_radius=str(radius), mass_radius=str(width), schur_gap_in_box=str(gap),
                               action_ceiling_in_box=price, **geometry))
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt',type=Path)
    parser.add_argument('--refactor',action='store_true',help='Repeat all four dense shifted factorizations')
    args=parser.parse_args()
    print(json.dumps(read(args.receipt,args.refactor),indent=2))
